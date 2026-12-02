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
def q11EdgeS003G020082F01U : Rat := ((4914843397068719354269 : Rat) / 1273591196524462405000)
def q11EdgeS003G020082F01LogArgument : Rat := ((24310328859827405960730544173237148328524361 : Rat) / 1622034535864611819557033574258384025000000)
def q11EdgeS003G020082F01AtanArgument : Rat := ((4914843397068719354269 : Rat) / 393247049725000000000)
theorem q11EdgeS003G020082F01U_exact : q11EdgeS003G020082X + frequencyEdge 1 = q11EdgeS003G020082F01U := by
  have hBridge1 : q11EdgeS003G020082X = N3.frac (3004456602282025746769) (1273591196524462405000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004456602282025746769 : Int) * 2 + (3 : Int) * 1273591196524462405000) * (1273591196524462405000 : Int) = (4914843397068719354269 : Int) * 1273591196524462405000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G020082X + frequencyEdge 1) = N3.frac (4914843397068719354269) (1273591196524462405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G020082F01U = N3.frac (4914843397068719354269) (1273591196524462405000) := rfl
  have hInt9 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4914843397068719354269 : Int) * 1273591196524462405000 = (4914843397068719354269 : Int) * 1273591196524462405000 := rfl
  have hBridge12 : (q11EdgeS003G020082X + frequencyEdge 1) = q11EdgeS003G020082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G020082F01LogArgument_exact : q11EdgeS003G020082F01U ^ 2 + q11EdgeS003G020082Y ^ 2 = q11EdgeS003G020082F01LogArgument := by
  have hBridge1 : q11EdgeS003G020082F01U = N3.frac (4914843397068719354269) (1273591196524462405000) := rfl
  have hInt2 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4914843397068719354269 : Int) * (4914843397068719354269 : Int) * (1622034535864611819557033574258384025000000 : Int) = (24155685617709989338154919173237148328524361 : Int) * 1273591196524462405000 * 1273591196524462405000 := rfl
  have hBridge6 : (q11EdgeS003G020082F01U * q11EdgeS003G020082F01U) = N3.frac (24155685617709989338154919173237148328524361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F01U ^ 2) = (q11EdgeS003G020082F01U * q11EdgeS003G020082F01U) := pow_two q11EdgeS003G020082F01U
  have hBridge8 : (q11EdgeS003G020082F01U ^ 2) = N3.frac (24155685617709989338154919173237148328524361) (1622034535864611819557033574258384025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((24155685617709989338154919173237148328524361 : Int) * 64881381434584472782281342970335361 + (6185729684696664903025000000000000 : Int) * 1622034535864611819557033574258384025000000) * (1622034535864611819557033574258384025000000 : Int) = (24310328859827405960730544173237148328524361 : Int) * 1622034535864611819557033574258384025000000 * 64881381434584472782281342970335361 := rfl
  have hBridge21 : ((q11EdgeS003G020082F01U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = N3.frac (24310328859827405960730544173237148328524361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G020082F01LogArgument = N3.frac (24310328859827405960730544173237148328524361) (1622034535864611819557033574258384025000000) := rfl
  have hInt23 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24310328859827405960730544173237148328524361 : Int) * 1622034535864611819557033574258384025000000 = (24310328859827405960730544173237148328524361 : Int) * 1622034535864611819557033574258384025000000 := rfl
  have hBridge26 : ((q11EdgeS003G020082F01U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = q11EdgeS003G020082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G020082F01AtanArgument_exact : q11EdgeS003G020082F01U / q11EdgeS003G020082Y = q11EdgeS003G020082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G020082F01U = N3.frac (4914843397068719354269) (1273591196524462405000) := rfl
  have hBridge2 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78649409945000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4914843397068719354269 : Int) * 254718239304892481 * (393247049725000000000 : Int) = (4914843397068719354269 : Int) * 1273591196524462405000 * (78649409945000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G020082F01U / q11EdgeS003G020082Y) = N3.frac (4914843397068719354269) (393247049725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G020082F01AtanArgument = N3.frac (4914843397068719354269) (393247049725000000000) := rfl
  have hInt10 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4914843397068719354269 : Int) * 393247049725000000000 = (4914843397068719354269 : Int) * 393247049725000000000 := rfl
  have hBridge13 : (q11EdgeS003G020082F01U / q11EdgeS003G020082Y) = q11EdgeS003G020082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G020082F01LogK : Int := 4
def q11EdgeS003G020082F01LogDown : Rat := ((514968405909 : Rat) / 549755813888)
def q11EdgeS003G020082F01LogUp : Rat := ((1029936811819 : Rat) / 1099511627776)
def q11EdgeS003G020082F01LogY : Rat := ((-34787407979 : Rat) / 1064724219797)
theorem q11EdgeS003G020082F01LogK_exact : logRed q11EdgeS003G020082F01LogArgument = q11EdgeS003G020082F01LogK := by
  have hBridge1 : q11EdgeS003G020082F01LogArgument = N3.frac (24310328859827405960730544173237148328524361) (1622034535864611819557033574258384025000000) := rfl
  have hInt2 : (1622034535864611819557033574258384025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-314270055934642836230261113374881292410759 : Int) * 24310328859827405960730544173237148328524361 + (4710139174993015099131657371204832339292430 : Int) * 1622034535864611819557033574258384025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G020082F01LogArgument.num = (24310328859827405960730544173237148328524361 : Int) ∧ q11EdgeS003G020082F01LogArgument.den = (1622034535864611819557033574258384025000000 : Nat) := N3.canonical hInt2 (-314270055934642836230261113374881292410759) (4710139174993015099131657371204832339292430) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 24310328859827405960730544173237148328524361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (24310328859827405960730544173237148328524361 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 24310328859827405960730544173237148328524361 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1622034535864611819557033574258384025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1622034535864611819557033574258384025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1622034535864611819557033574258384025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25952552573833789112912537188134144400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24310328859827405960730544173237148328524361 : Int) * 1 * (25952552573833789112912537188134144400000000 : Int) = (24310328859827405960730544173237148328524361 : Int) * 1622034535864611819557033574258384025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G020082F01LogArgument / pow2z (4 : Int)) = N3.frac (24310328859827405960730544173237148328524361) (25952552573833789112912537188134144400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25952552573833789112912537188134144400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25952552573833789112912537188134144399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (24310328859827405960730544173237148328524361 : Int) * 3 ≤ (4 : Int) * 25952552573833789112912537188134144400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30879223715852938569458516232825132614426917 rfl
  have hBridge42 : (q11EdgeS003G020082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25952552573833789112912537188134144400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25952552573833789112912537188134144399999999 rfl
  have hInt45 : (2 : Int) * 25952552573833789112912537188134144400000000 ≤ (24310328859827405960730544173237148328524361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21025881431814639656366558143443156185573083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G020082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G020082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G020082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 24310328859827405960730544173237148328524361 : Int) - (Nat.log2 1622034535864611819557033574258384025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G020082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G020082F01LogDown_exact : rdn (q11EdgeS003G020082F01LogArgument / pow2z q11EdgeS003G020082F01LogK) = q11EdgeS003G020082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G020082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G020082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F01LogArgument = N3.frac (24310328859827405960730544173237148328524361) (1622034535864611819557033574258384025000000) := rfl
  have hInt10 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25952552573833789112912537188134144400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24310328859827405960730544173237148328524361 : Int) * 1 * (25952552573833789112912537188134144400000000 : Int) = (24310328859827405960730544173237148328524361 : Int) * 1622034535864611819557033574258384025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F01LogArgument / pow2z q11EdgeS003G020082F01LogK) = N3.frac (24310328859827405960730544173237148328524361) (25952552573833789112912537188134144400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25952552573833789112912537188134144400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1029936811818 : Int) * 25952552573833789112912537188134144400000000 ≤ (24310328859827405960730544173237148328524361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5298453902708790210005950524939255980251136 rfl
  have hInt18 : (24310328859827405960730544173237148328524361 : Int) * 1099511627776 < ((1029936811818 : Int)+1) * 25952552573833789112912537188134144400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20654098671124998902906586663194888419748863 rfl
  have hBridge19 : (rdn (q11EdgeS003G020082F01LogArgument / pow2z q11EdgeS003G020082F01LogK)) = N3.frac (1029936811818) 1099511627776 := root129_rdn_cert (1029936811818 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082F01LogDown = N3.frac (514968405909) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1029936811818 : Int) * 549755813888 = (514968405909 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G020082F01LogArgument / pow2z q11EdgeS003G020082F01LogK)) = q11EdgeS003G020082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082F01LogUp_exact : rup (q11EdgeS003G020082F01LogArgument / pow2z q11EdgeS003G020082F01LogK) = q11EdgeS003G020082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G020082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G020082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F01LogArgument = N3.frac (24310328859827405960730544173237148328524361) (1622034535864611819557033574258384025000000) := rfl
  have hInt10 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25952552573833789112912537188134144400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24310328859827405960730544173237148328524361 : Int) * 1 * (25952552573833789112912537188134144400000000 : Int) = (24310328859827405960730544173237148328524361 : Int) * 1622034535864611819557033574258384025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F01LogArgument / pow2z q11EdgeS003G020082F01LogK) = N3.frac (24310328859827405960730544173237148328524361) (25952552573833789112912537188134144400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25952552573833789112912537188134144400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1029936811819 : Int)-1) * 25952552573833789112912537188134144400000000 < (24310328859827405960730544173237148328524361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5298453902708790210005950524939255980251135 rfl
  have hInt18 : (24310328859827405960730544173237148328524361 : Int) * 1099511627776 ≤ (1029936811819 : Int) * 25952552573833789112912537188134144400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20654098671124998902906586663194888419748864 rfl
  have hBridge19 : (rup (q11EdgeS003G020082F01LogArgument / pow2z q11EdgeS003G020082F01LogK)) = N3.frac (1029936811819) 1099511627776 := root129_rup_cert (1029936811819 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082F01LogUp = N3.frac (1029936811819) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1029936811819 : Int) * 1099511627776 = (1029936811819 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G020082F01LogArgument / pow2z q11EdgeS003G020082F01LogK)) = q11EdgeS003G020082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082F01LogY_exact : logCoordinate q11EdgeS003G020082F01LogDown = q11EdgeS003G020082F01LogY := by
  have hBridge1 : q11EdgeS003G020082F01LogDown = N3.frac (514968405909) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((514968405909 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-34787407979 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G020082F01LogDown - (1 : Rat)) = N3.frac (-34787407979) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((514968405909 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1064724219797 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G020082F01LogDown + (1 : Rat)) = N3.frac (1064724219797) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-34787407979 : Int) * 549755813888 * (1064724219797 : Int) = (-34787407979 : Int) * 549755813888 * (1064724219797 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G020082F01LogDown - (1 : Rat)) / (q11EdgeS003G020082F01LogDown + (1 : Rat))) = N3.frac (-34787407979) (1064724219797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G020082F01LogDown = ((q11EdgeS003G020082F01LogDown - (1 : Rat)) / (q11EdgeS003G020082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G020082F01LogDown = N3.frac (-34787407979) (1064724219797) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G020082F01LogY = N3.frac (-34787407979) (1064724219797) := rfl
  have hInt23 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-34787407979 : Int) * 1064724219797 = (-34787407979 : Int) * 1064724219797 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G020082F01LogDown = q11EdgeS003G020082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G020082F01LogH0 : Rat := ((927109733156806764655237269718758848409005503149110626428263527491172704159163195524852638801583963028413109627026216248596 : Rat) / 926779741133892870655348405059612707492957190845645642342497763323195422879955803695746420438360144365679902520715379399255)
def q11EdgeS003G020082F01LogH1 : Rat := ((272683776762556467325727212901159128908034368275321129668886920045263375320955252039083558524068901 : Rat) / 817527302049953525349684958510237042211364314075776877203751315102628215596202053098391513058551695)
def q11EdgeS003G020082F01LogH2 : Rat := ((144340861867720378674684282907188812749756354478392725114897502928853352096 : Rat) / 721153969959857560577710382281678151856102205496605021320371632810385502855)
def q11EdgeS003G020082F01LogH3 : Rat := ((18190575514162849960980754874752764974323121924105 : Rat) / 127228301020602644066980400987795988560127911746419)
def q11EdgeS003G020082F01LogH4 : Rat := ((12480905780230710569713268 : Rat) / 112230128758010706305399691)
def q11EdgeS003G020082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082F01LogP1 : Rat := ((1210163753897392864441 : Rat) / 1133637664222330366721209)
def q11EdgeS003G020082F01LogP2 : Rat := ((1464496311247029643299995567295623002242481 : Rat) / 1285134353743461051181620211997939278385130421681)
def q11EdgeS003G020082F01LogP3 : Rat := ((1772280353587590042951424156955656698884910128815221191044518121 : Rat) / 1456876706989611233490324004609450811830509506053747517818932591536132329)
def q11EdgeS003G020082F01LogP4 : Rat := ((2144749445656156723702002393910507311332954095785301231167909677618311926354721035361 : Rat) / 1651570307171623283534717087899468772144170331466215913542931949702279223426670814340184874865761)
def q11EdgeS003G020082F01LogP5 : Rat := ((2595498040324607016857024617679885599975416532656814678040812705813410835758350623687009219199085040498201 : Rat) / 1872282305320995698293633141534571126248398365344738671398985380450899844201930916557063475633050796698343237415586625049)
def q11EdgeS003G020082F01LogP6 : Rat := ((3140977651712553186827732392059853804889112209049344833226363735183180270705676794624495830727668474632901688247386085097370641 : Rat) / 2122489739368893545115290630866531605199847271155673225006588000322913150204329563175499665538250403184380197858374194414439941901106752198964241)
theorem q11EdgeS003G020082F01LogH6_exact : hsum (q11EdgeS003G020082F01LogY ^ 2) 6 0 = q11EdgeS003G020082F01LogH6 := by
  have hBridge1 : q11EdgeS003G020082F01LogY = N3.frac (-34787407979) (1064724219797) := rfl
  have hInt2 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34787407979 : Int) * (-34787407979 : Int) * (1133637664222330366721209 : Int) = (1210163753897392864441 : Int) * 1064724219797 * 1064724219797 := rfl
  have hBridge6 : (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) = N3.frac (1210163753897392864441) (1133637664222330366721209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F01LogY ^ 2) = (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) := pow_two q11EdgeS003G020082F01LogY
  have hBridge8 : (q11EdgeS003G020082F01LogY ^ 2) = N3.frac (1210163753897392864441) (1133637664222330366721209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G020082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G020082F01LogH5_exact : hsum (q11EdgeS003G020082F01LogY ^ 2) 5 1 = q11EdgeS003G020082F01LogH5 := by
  have hBridge1 : q11EdgeS003G020082F01LogY = N3.frac (-34787407979) (1064724219797) := rfl
  have hInt2 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34787407979 : Int) * (-34787407979 : Int) * (1133637664222330366721209 : Int) = (1210163753897392864441 : Int) * 1064724219797 * 1064724219797 := rfl
  have hBridge6 : (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) = N3.frac (1210163753897392864441) (1133637664222330366721209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F01LogY ^ 2) = (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) := pow_two q11EdgeS003G020082F01LogY
  have hBridge8 : (q11EdgeS003G020082F01LogY ^ 2) = N3.frac (1210163753897392864441) (1133637664222330366721209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210163753897392864441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1133637664222330366721209 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G020082F01LogY ^ 2) * q11EdgeS003G020082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082F01LogY ^ 2) * q11EdgeS003G020082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082F01LogY ^ 2) * q11EdgeS003G020082F01LogH6)) = q11EdgeS003G020082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F01LogY ^ 2) 5 0 q11EdgeS003G020082F01LogH6 q11EdgeS003G020082F01LogH5 q11EdgeS003G020082F01LogH6_exact hBridge32
theorem q11EdgeS003G020082F01LogH4_exact : hsum (q11EdgeS003G020082F01LogY ^ 2) 4 2 = q11EdgeS003G020082F01LogH4 := by
  have hBridge1 : q11EdgeS003G020082F01LogY = N3.frac (-34787407979) (1064724219797) := rfl
  have hInt2 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34787407979 : Int) * (-34787407979 : Int) * (1133637664222330366721209 : Int) = (1210163753897392864441 : Int) * 1064724219797 * 1064724219797 := rfl
  have hBridge6 : (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) = N3.frac (1210163753897392864441) (1133637664222330366721209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F01LogY ^ 2) = (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) := pow_two q11EdgeS003G020082F01LogY
  have hBridge8 : (q11EdgeS003G020082F01LogY ^ 2) = N3.frac (1210163753897392864441) (1133637664222330366721209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F01LogH4 = N3.frac (12480905780230710569713268) (112230128758010706305399691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12470014306445634033933299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210163753897392864441 : Int) * (1 : Int) * (12470014306445634033933299 : Int) = (1210163753897392864441 : Int) * 1133637664222330366721209 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G020082F01LogY ^ 2) * q11EdgeS003G020082F01LogH5) = N3.frac (1210163753897392864441) (12470014306445634033933299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12470014306445634033933299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (112230128758010706305399691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12470014306445634033933299 + (1210163753897392864441 : Int) * 9) * (112230128758010706305399691 : Int) = (12480905780230710569713268 : Int) * 9 * 12470014306445634033933299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082F01LogY ^ 2) * q11EdgeS003G020082F01LogH5)) = N3.frac (12480905780230710569713268) (112230128758010706305399691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (112230128758010706305399691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (112230128758010706305399691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12480905780230710569713268 : Int) * 112230128758010706305399691 = (12480905780230710569713268 : Int) * 112230128758010706305399691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082F01LogY ^ 2) * q11EdgeS003G020082F01LogH5)) = q11EdgeS003G020082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F01LogY ^ 2) 4 1 q11EdgeS003G020082F01LogH5 q11EdgeS003G020082F01LogH4 q11EdgeS003G020082F01LogH5_exact hBridge32
theorem q11EdgeS003G020082F01LogH3_exact : hsum (q11EdgeS003G020082F01LogY ^ 2) 3 3 = q11EdgeS003G020082F01LogH3 := by
  have hBridge1 : q11EdgeS003G020082F01LogY = N3.frac (-34787407979) (1064724219797) := rfl
  have hInt2 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34787407979 : Int) * (-34787407979 : Int) * (1133637664222330366721209 : Int) = (1210163753897392864441 : Int) * 1064724219797 * 1064724219797 := rfl
  have hBridge6 : (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) = N3.frac (1210163753897392864441) (1133637664222330366721209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F01LogY ^ 2) = (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) := pow_two q11EdgeS003G020082F01LogY
  have hBridge8 : (q11EdgeS003G020082F01LogY ^ 2) = N3.frac (1210163753897392864441) (1133637664222330366721209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F01LogH3 = N3.frac (18190575514162849960980754874752764974323121924105) (127228301020602644066980400987795988560127911746419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F01LogH4 = N3.frac (12480905780230710569713268) (112230128758010706305399691) := rfl
  have hInt19 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (112230128758010706305399691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127228301020602644066980400987795988560127911746419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210163753897392864441 : Int) * (12480905780230710569713268 : Int) * (127228301020602644066980400987795988560127911746419 : Int) = (15103939791043665697840447924766608590563103188 : Int) * 1133637664222330366721209 * 112230128758010706305399691 := rfl
  have hBridge23 : ((q11EdgeS003G020082F01LogY ^ 2) * q11EdgeS003G020082F01LogH4) = N3.frac (15103939791043665697840447924766608590563103188) (127228301020602644066980400987795988560127911746419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (127228301020602644066980400987795988560127911746419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (127228301020602644066980400987795988560127911746419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 127228301020602644066980400987795988560127911746419 + (15103939791043665697840447924766608590563103188 : Int) * 7) * (127228301020602644066980400987795988560127911746419 : Int) = (18190575514162849960980754874752764974323121924105 : Int) * 7 * 127228301020602644066980400987795988560127911746419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082F01LogY ^ 2) * q11EdgeS003G020082F01LogH4)) = N3.frac (18190575514162849960980754874752764974323121924105) (127228301020602644066980400987795988560127911746419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (127228301020602644066980400987795988560127911746419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (127228301020602644066980400987795988560127911746419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18190575514162849960980754874752764974323121924105 : Int) * 127228301020602644066980400987795988560127911746419 = (18190575514162849960980754874752764974323121924105 : Int) * 127228301020602644066980400987795988560127911746419 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082F01LogY ^ 2) * q11EdgeS003G020082F01LogH4)) = q11EdgeS003G020082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F01LogY ^ 2) 3 2 q11EdgeS003G020082F01LogH4 q11EdgeS003G020082F01LogH3 q11EdgeS003G020082F01LogH4_exact hBridge32
theorem q11EdgeS003G020082F01LogH2_exact : hsum (q11EdgeS003G020082F01LogY ^ 2) 2 4 = q11EdgeS003G020082F01LogH2 := by
  have hBridge1 : q11EdgeS003G020082F01LogY = N3.frac (-34787407979) (1064724219797) := rfl
  have hInt2 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34787407979 : Int) * (-34787407979 : Int) * (1133637664222330366721209 : Int) = (1210163753897392864441 : Int) * 1064724219797 * 1064724219797 := rfl
  have hBridge6 : (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) = N3.frac (1210163753897392864441) (1133637664222330366721209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F01LogY ^ 2) = (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) := pow_two q11EdgeS003G020082F01LogY
  have hBridge8 : (q11EdgeS003G020082F01LogY ^ 2) = N3.frac (1210163753897392864441) (1133637664222330366721209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F01LogH2 = N3.frac (144340861867720378674684282907188812749756354478392725114897502928853352096) (721153969959857560577710382281678151856102205496605021320371632810385502855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F01LogH3 = N3.frac (18190575514162849960980754874752764974323121924105) (127228301020602644066980400987795988560127911746419) := rfl
  have hInt19 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (127228301020602644066980400987795988560127911746419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144230793991971512115542076456335630371220441099321004264074326562077100571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210163753897392864441 : Int) * (18190575514162849960980754874752764974323121924105 : Int) * (144230793991971512115542076456335630371220441099321004264074326562077100571 : Int) = (22013575149773311828441290170636475707182675814344170164635273355250305 : Int) * 1133637664222330366721209 * 127228301020602644066980400987795988560127911746419 := rfl
  have hBridge23 : ((q11EdgeS003G020082F01LogY ^ 2) * q11EdgeS003G020082F01LogH3) = N3.frac (22013575149773311828441290170636475707182675814344170164635273355250305) (144230793991971512115542076456335630371220441099321004264074326562077100571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144230793991971512115542076456335630371220441099321004264074326562077100571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (721153969959857560577710382281678151856102205496605021320371632810385502855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 144230793991971512115542076456335630371220441099321004264074326562077100571 + (22013575149773311828441290170636475707182675814344170164635273355250305 : Int) * 5) * (721153969959857560577710382281678151856102205496605021320371632810385502855 : Int) = (144340861867720378674684282907188812749756354478392725114897502928853352096 : Int) * 5 * 144230793991971512115542076456335630371220441099321004264074326562077100571 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082F01LogY ^ 2) * q11EdgeS003G020082F01LogH3)) = N3.frac (144340861867720378674684282907188812749756354478392725114897502928853352096) (721153969959857560577710382281678151856102205496605021320371632810385502855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (721153969959857560577710382281678151856102205496605021320371632810385502855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (721153969959857560577710382281678151856102205496605021320371632810385502855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144340861867720378674684282907188812749756354478392725114897502928853352096 : Int) * 721153969959857560577710382281678151856102205496605021320371632810385502855 = (144340861867720378674684282907188812749756354478392725114897502928853352096 : Int) * 721153969959857560577710382281678151856102205496605021320371632810385502855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082F01LogY ^ 2) * q11EdgeS003G020082F01LogH3)) = q11EdgeS003G020082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F01LogY ^ 2) 2 3 q11EdgeS003G020082F01LogH3 q11EdgeS003G020082F01LogH2 q11EdgeS003G020082F01LogH3_exact hBridge32
theorem q11EdgeS003G020082F01LogH1_exact : hsum (q11EdgeS003G020082F01LogY ^ 2) 1 5 = q11EdgeS003G020082F01LogH1 := by
  have hBridge1 : q11EdgeS003G020082F01LogY = N3.frac (-34787407979) (1064724219797) := rfl
  have hInt2 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34787407979 : Int) * (-34787407979 : Int) * (1133637664222330366721209 : Int) = (1210163753897392864441 : Int) * 1064724219797 * 1064724219797 := rfl
  have hBridge6 : (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) = N3.frac (1210163753897392864441) (1133637664222330366721209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F01LogY ^ 2) = (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) := pow_two q11EdgeS003G020082F01LogY
  have hBridge8 : (q11EdgeS003G020082F01LogY ^ 2) = N3.frac (1210163753897392864441) (1133637664222330366721209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F01LogH1 = N3.frac (272683776762556467325727212901159128908034368275321129668886920045263375320955252039083558524068901) (817527302049953525349684958510237042211364314075776877203751315102628215596202053098391513058551695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F01LogH2 = N3.frac (144340861867720378674684282907188812749756354478392725114897502928853352096) (721153969959857560577710382281678151856102205496605021320371632810385502855) := rfl
  have hInt19 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (721153969959857560577710382281678151856102205496605021320371632810385502855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (817527302049953525349684958510237042211364314075776877203751315102628215596202053098391513058551695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210163753897392864441 : Int) * (144340861867720378674684282907188812749756354478392725114897502928853352096 : Int) * (817527302049953525349684958510237042211364314075776877203751315102628215596202053098391513058551695 : Int) = (174676079238625542498893397746781504246263583395503934303148344387303455554567672953054171218336 : Int) * 1133637664222330366721209 * 721153969959857560577710382281678151856102205496605021320371632810385502855 := rfl
  have hBridge23 : ((q11EdgeS003G020082F01LogY ^ 2) * q11EdgeS003G020082F01LogH2) = N3.frac (174676079238625542498893397746781504246263583395503934303148344387303455554567672953054171218336) (817527302049953525349684958510237042211364314075776877203751315102628215596202053098391513058551695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (817527302049953525349684958510237042211364314075776877203751315102628215596202053098391513058551695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (817527302049953525349684958510237042211364314075776877203751315102628215596202053098391513058551695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 817527302049953525349684958510237042211364314075776877203751315102628215596202053098391513058551695 + (174676079238625542498893397746781504246263583395503934303148344387303455554567672953054171218336 : Int) * 3) * (817527302049953525349684958510237042211364314075776877203751315102628215596202053098391513058551695 : Int) = (272683776762556467325727212901159128908034368275321129668886920045263375320955252039083558524068901 : Int) * 3 * 817527302049953525349684958510237042211364314075776877203751315102628215596202053098391513058551695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082F01LogY ^ 2) * q11EdgeS003G020082F01LogH2)) = N3.frac (272683776762556467325727212901159128908034368275321129668886920045263375320955252039083558524068901) (817527302049953525349684958510237042211364314075776877203751315102628215596202053098391513058551695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (817527302049953525349684958510237042211364314075776877203751315102628215596202053098391513058551695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (817527302049953525349684958510237042211364314075776877203751315102628215596202053098391513058551695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272683776762556467325727212901159128908034368275321129668886920045263375320955252039083558524068901 : Int) * 817527302049953525349684958510237042211364314075776877203751315102628215596202053098391513058551695 = (272683776762556467325727212901159128908034368275321129668886920045263375320955252039083558524068901 : Int) * 817527302049953525349684958510237042211364314075776877203751315102628215596202053098391513058551695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082F01LogY ^ 2) * q11EdgeS003G020082F01LogH2)) = q11EdgeS003G020082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F01LogY ^ 2) 1 4 q11EdgeS003G020082F01LogH2 q11EdgeS003G020082F01LogH1 q11EdgeS003G020082F01LogH2_exact hBridge32
theorem q11EdgeS003G020082F01LogH0_exact : hsum (q11EdgeS003G020082F01LogY ^ 2) 0 6 = q11EdgeS003G020082F01LogH0 := by
  have hBridge1 : q11EdgeS003G020082F01LogY = N3.frac (-34787407979) (1064724219797) := rfl
  have hInt2 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34787407979 : Int) * (-34787407979 : Int) * (1133637664222330366721209 : Int) = (1210163753897392864441 : Int) * 1064724219797 * 1064724219797 := rfl
  have hBridge6 : (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) = N3.frac (1210163753897392864441) (1133637664222330366721209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F01LogY ^ 2) = (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) := pow_two q11EdgeS003G020082F01LogY
  have hBridge8 : (q11EdgeS003G020082F01LogY ^ 2) = N3.frac (1210163753897392864441) (1133637664222330366721209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F01LogH0 = N3.frac (927109733156806764655237269718758848409005503149110626428263527491172704159163195524852638801583963028413109627026216248596) (926779741133892870655348405059612707492957190845645642342497763323195422879955803695746420438360144365679902520715379399255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F01LogH1 = N3.frac (272683776762556467325727212901159128908034368275321129668886920045263375320955252039083558524068901) (817527302049953525349684958510237042211364314075776877203751315102628215596202053098391513058551695) := rfl
  have hInt19 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (817527302049953525349684958510237042211364314075776877203751315102628215596202053098391513058551695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (926779741133892870655348405059612707492957190845645642342497763323195422879955803695746420438360144365679902520715379399255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210163753897392864441 : Int) * (272683776762556467325727212901159128908034368275321129668886920045263375320955252039083558524068901 : Int) * (926779741133892870655348405059612707492957190845645642342497763323195422879955803695746420438360144365679902520715379399255 : Int) = (329992022913893999888864659146140916048312303464984085765764167977281279207391829106218363223818662733207106310836849341 : Int) * 1133637664222330366721209 * 817527302049953525349684958510237042211364314075776877203751315102628215596202053098391513058551695 := rfl
  have hBridge23 : ((q11EdgeS003G020082F01LogY ^ 2) * q11EdgeS003G020082F01LogH1) = N3.frac (329992022913893999888864659146140916048312303464984085765764167977281279207391829106218363223818662733207106310836849341) (926779741133892870655348405059612707492957190845645642342497763323195422879955803695746420438360144365679902520715379399255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (926779741133892870655348405059612707492957190845645642342497763323195422879955803695746420438360144365679902520715379399255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (926779741133892870655348405059612707492957190845645642342497763323195422879955803695746420438360144365679902520715379399255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 926779741133892870655348405059612707492957190845645642342497763323195422879955803695746420438360144365679902520715379399255 + (329992022913893999888864659146140916048312303464984085765764167977281279207391829106218363223818662733207106310836849341 : Int) * 1) * (926779741133892870655348405059612707492957190845645642342497763323195422879955803695746420438360144365679902520715379399255 : Int) = (927109733156806764655237269718758848409005503149110626428263527491172704159163195524852638801583963028413109627026216248596 : Int) * 1 * 926779741133892870655348405059612707492957190845645642342497763323195422879955803695746420438360144365679902520715379399255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082F01LogY ^ 2) * q11EdgeS003G020082F01LogH1)) = N3.frac (927109733156806764655237269718758848409005503149110626428263527491172704159163195524852638801583963028413109627026216248596) (926779741133892870655348405059612707492957190845645642342497763323195422879955803695746420438360144365679902520715379399255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (926779741133892870655348405059612707492957190845645642342497763323195422879955803695746420438360144365679902520715379399255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (926779741133892870655348405059612707492957190845645642342497763323195422879955803695746420438360144365679902520715379399255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (927109733156806764655237269718758848409005503149110626428263527491172704159163195524852638801583963028413109627026216248596 : Int) * 926779741133892870655348405059612707492957190845645642342497763323195422879955803695746420438360144365679902520715379399255 = (927109733156806764655237269718758848409005503149110626428263527491172704159163195524852638801583963028413109627026216248596 : Int) * 926779741133892870655348405059612707492957190845645642342497763323195422879955803695746420438360144365679902520715379399255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082F01LogY ^ 2) * q11EdgeS003G020082F01LogH1)) = q11EdgeS003G020082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F01LogY ^ 2) 0 5 q11EdgeS003G020082F01LogH1 q11EdgeS003G020082F01LogH0 q11EdgeS003G020082F01LogH1_exact hBridge32
theorem q11EdgeS003G020082F01LogP0_exact : (q11EdgeS003G020082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G020082F01LogP0 := by
  have hBridge1 : q11EdgeS003G020082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G020082F01LogP1_exact : (q11EdgeS003G020082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G020082F01LogP1 := by
  have hBridge1 : q11EdgeS003G020082F01LogP1 = N3.frac (1210163753897392864441) (1133637664222330366721209) := rfl
  have hBridge2 : q11EdgeS003G020082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082F01LogY = N3.frac (-34787407979) (1064724219797) := rfl
  have hInt4 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34787407979 : Int) * (-34787407979 : Int) * (1133637664222330366721209 : Int) = (1210163753897392864441 : Int) * 1064724219797 * 1064724219797 := rfl
  have hBridge8 : (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) = N3.frac (1210163753897392864441) (1133637664222330366721209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F01LogY ^ 2) = (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) := pow_two q11EdgeS003G020082F01LogY
  have hBridge10 : (q11EdgeS003G020082F01LogY ^ 2) = N3.frac (1210163753897392864441) (1133637664222330366721209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1210163753897392864441 : Int) * (1133637664222330366721209 : Int) = (1210163753897392864441 : Int) * 1 * 1133637664222330366721209 := rfl
  have hBridge15 : (q11EdgeS003G020082F01LogP0 * (q11EdgeS003G020082F01LogY ^ 2)) = N3.frac (1210163753897392864441) (1133637664222330366721209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1210163753897392864441 : Int) * 1133637664222330366721209 = (1210163753897392864441 : Int) * 1133637664222330366721209 := rfl
  have hBridge19 : (q11EdgeS003G020082F01LogP0 * (q11EdgeS003G020082F01LogY ^ 2)) = q11EdgeS003G020082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F01LogY ^ 2) 0 q11EdgeS003G020082F01LogP0 q11EdgeS003G020082F01LogP1 q11EdgeS003G020082F01LogP0_exact hBridge19
theorem q11EdgeS003G020082F01LogP2_exact : (q11EdgeS003G020082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G020082F01LogP2 := by
  have hBridge1 : q11EdgeS003G020082F01LogP2 = N3.frac (1464496311247029643299995567295623002242481) (1285134353743461051181620211997939278385130421681) := rfl
  have hBridge2 : q11EdgeS003G020082F01LogP1 = N3.frac (1210163753897392864441) (1133637664222330366721209) := rfl
  have hBridge3 : q11EdgeS003G020082F01LogY = N3.frac (-34787407979) (1064724219797) := rfl
  have hInt4 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34787407979 : Int) * (-34787407979 : Int) * (1133637664222330366721209 : Int) = (1210163753897392864441 : Int) * 1064724219797 * 1064724219797 := rfl
  have hBridge8 : (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) = N3.frac (1210163753897392864441) (1133637664222330366721209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F01LogY ^ 2) = (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) := pow_two q11EdgeS003G020082F01LogY
  have hBridge10 : (q11EdgeS003G020082F01LogY ^ 2) = N3.frac (1210163753897392864441) (1133637664222330366721209) := hBridge9.trans hBridge8
  have hInt11 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1285134353743461051181620211997939278385130421681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1210163753897392864441 : Int) * (1210163753897392864441 : Int) * (1285134353743461051181620211997939278385130421681 : Int) = (1464496311247029643299995567295623002242481 : Int) * 1133637664222330366721209 * 1133637664222330366721209 := rfl
  have hBridge15 : (q11EdgeS003G020082F01LogP1 * (q11EdgeS003G020082F01LogY ^ 2)) = N3.frac (1464496311247029643299995567295623002242481) (1285134353743461051181620211997939278385130421681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1285134353743461051181620211997939278385130421681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1285134353743461051181620211997939278385130421681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1464496311247029643299995567295623002242481 : Int) * 1285134353743461051181620211997939278385130421681 = (1464496311247029643299995567295623002242481 : Int) * 1285134353743461051181620211997939278385130421681 := rfl
  have hBridge19 : (q11EdgeS003G020082F01LogP1 * (q11EdgeS003G020082F01LogY ^ 2)) = q11EdgeS003G020082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F01LogY ^ 2) 1 q11EdgeS003G020082F01LogP1 q11EdgeS003G020082F01LogP2 q11EdgeS003G020082F01LogP1_exact hBridge19
theorem q11EdgeS003G020082F01LogP3_exact : (q11EdgeS003G020082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G020082F01LogP3 := by
  have hBridge1 : q11EdgeS003G020082F01LogP3 = N3.frac (1772280353587590042951424156955656698884910128815221191044518121) (1456876706989611233490324004609450811830509506053747517818932591536132329) := rfl
  have hBridge2 : q11EdgeS003G020082F01LogP2 = N3.frac (1464496311247029643299995567295623002242481) (1285134353743461051181620211997939278385130421681) := rfl
  have hBridge3 : q11EdgeS003G020082F01LogY = N3.frac (-34787407979) (1064724219797) := rfl
  have hInt4 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34787407979 : Int) * (-34787407979 : Int) * (1133637664222330366721209 : Int) = (1210163753897392864441 : Int) * 1064724219797 * 1064724219797 := rfl
  have hBridge8 : (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) = N3.frac (1210163753897392864441) (1133637664222330366721209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F01LogY ^ 2) = (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) := pow_two q11EdgeS003G020082F01LogY
  have hBridge10 : (q11EdgeS003G020082F01LogY ^ 2) = N3.frac (1210163753897392864441) (1133637664222330366721209) := hBridge9.trans hBridge8
  have hInt11 : (1285134353743461051181620211997939278385130421681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1456876706989611233490324004609450811830509506053747517818932591536132329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1464496311247029643299995567295623002242481 : Int) * (1210163753897392864441 : Int) * (1456876706989611233490324004609450811830509506053747517818932591536132329 : Int) = (1772280353587590042951424156955656698884910128815221191044518121 : Int) * 1285134353743461051181620211997939278385130421681 * 1133637664222330366721209 := rfl
  have hBridge15 : (q11EdgeS003G020082F01LogP2 * (q11EdgeS003G020082F01LogY ^ 2)) = N3.frac (1772280353587590042951424156955656698884910128815221191044518121) (1456876706989611233490324004609450811830509506053747517818932591536132329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1456876706989611233490324004609450811830509506053747517818932591536132329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1456876706989611233490324004609450811830509506053747517818932591536132329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1772280353587590042951424156955656698884910128815221191044518121 : Int) * 1456876706989611233490324004609450811830509506053747517818932591536132329 = (1772280353587590042951424156955656698884910128815221191044518121 : Int) * 1456876706989611233490324004609450811830509506053747517818932591536132329 := rfl
  have hBridge19 : (q11EdgeS003G020082F01LogP2 * (q11EdgeS003G020082F01LogY ^ 2)) = q11EdgeS003G020082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F01LogY ^ 2) 2 q11EdgeS003G020082F01LogP2 q11EdgeS003G020082F01LogP3 q11EdgeS003G020082F01LogP2_exact hBridge19
theorem q11EdgeS003G020082F01LogP4_exact : (q11EdgeS003G020082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G020082F01LogP4 := by
  have hBridge1 : q11EdgeS003G020082F01LogP4 = N3.frac (2144749445656156723702002393910507311332954095785301231167909677618311926354721035361) (1651570307171623283534717087899468772144170331466215913542931949702279223426670814340184874865761) := rfl
  have hBridge2 : q11EdgeS003G020082F01LogP3 = N3.frac (1772280353587590042951424156955656698884910128815221191044518121) (1456876706989611233490324004609450811830509506053747517818932591536132329) := rfl
  have hBridge3 : q11EdgeS003G020082F01LogY = N3.frac (-34787407979) (1064724219797) := rfl
  have hInt4 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34787407979 : Int) * (-34787407979 : Int) * (1133637664222330366721209 : Int) = (1210163753897392864441 : Int) * 1064724219797 * 1064724219797 := rfl
  have hBridge8 : (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) = N3.frac (1210163753897392864441) (1133637664222330366721209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F01LogY ^ 2) = (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) := pow_two q11EdgeS003G020082F01LogY
  have hBridge10 : (q11EdgeS003G020082F01LogY ^ 2) = N3.frac (1210163753897392864441) (1133637664222330366721209) := hBridge9.trans hBridge8
  have hInt11 : (1456876706989611233490324004609450811830509506053747517818932591536132329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1651570307171623283534717087899468772144170331466215913542931949702279223426670814340184874865761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1772280353587590042951424156955656698884910128815221191044518121 : Int) * (1210163753897392864441 : Int) * (1651570307171623283534717087899468772144170331466215913542931949702279223426670814340184874865761 : Int) = (2144749445656156723702002393910507311332954095785301231167909677618311926354721035361 : Int) * 1456876706989611233490324004609450811830509506053747517818932591536132329 * 1133637664222330366721209 := rfl
  have hBridge15 : (q11EdgeS003G020082F01LogP3 * (q11EdgeS003G020082F01LogY ^ 2)) = N3.frac (2144749445656156723702002393910507311332954095785301231167909677618311926354721035361) (1651570307171623283534717087899468772144170331466215913542931949702279223426670814340184874865761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1651570307171623283534717087899468772144170331466215913542931949702279223426670814340184874865761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1651570307171623283534717087899468772144170331466215913542931949702279223426670814340184874865761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2144749445656156723702002393910507311332954095785301231167909677618311926354721035361 : Int) * 1651570307171623283534717087899468772144170331466215913542931949702279223426670814340184874865761 = (2144749445656156723702002393910507311332954095785301231167909677618311926354721035361 : Int) * 1651570307171623283534717087899468772144170331466215913542931949702279223426670814340184874865761 := rfl
  have hBridge19 : (q11EdgeS003G020082F01LogP3 * (q11EdgeS003G020082F01LogY ^ 2)) = q11EdgeS003G020082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F01LogY ^ 2) 3 q11EdgeS003G020082F01LogP3 q11EdgeS003G020082F01LogP4 q11EdgeS003G020082F01LogP3_exact hBridge19
theorem q11EdgeS003G020082F01LogP5_exact : (q11EdgeS003G020082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G020082F01LogP5 := by
  have hBridge1 : q11EdgeS003G020082F01LogP5 = N3.frac (2595498040324607016857024617679885599975416532656814678040812705813410835758350623687009219199085040498201) (1872282305320995698293633141534571126248398365344738671398985380450899844201930916557063475633050796698343237415586625049) := rfl
  have hBridge2 : q11EdgeS003G020082F01LogP4 = N3.frac (2144749445656156723702002393910507311332954095785301231167909677618311926354721035361) (1651570307171623283534717087899468772144170331466215913542931949702279223426670814340184874865761) := rfl
  have hBridge3 : q11EdgeS003G020082F01LogY = N3.frac (-34787407979) (1064724219797) := rfl
  have hInt4 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34787407979 : Int) * (-34787407979 : Int) * (1133637664222330366721209 : Int) = (1210163753897392864441 : Int) * 1064724219797 * 1064724219797 := rfl
  have hBridge8 : (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) = N3.frac (1210163753897392864441) (1133637664222330366721209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F01LogY ^ 2) = (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) := pow_two q11EdgeS003G020082F01LogY
  have hBridge10 : (q11EdgeS003G020082F01LogY ^ 2) = N3.frac (1210163753897392864441) (1133637664222330366721209) := hBridge9.trans hBridge8
  have hInt11 : (1651570307171623283534717087899468772144170331466215913542931949702279223426670814340184874865761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1872282305320995698293633141534571126248398365344738671398985380450899844201930916557063475633050796698343237415586625049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2144749445656156723702002393910507311332954095785301231167909677618311926354721035361 : Int) * (1210163753897392864441 : Int) * (1872282305320995698293633141534571126248398365344738671398985380450899844201930916557063475633050796698343237415586625049 : Int) = (2595498040324607016857024617679885599975416532656814678040812705813410835758350623687009219199085040498201 : Int) * 1651570307171623283534717087899468772144170331466215913542931949702279223426670814340184874865761 * 1133637664222330366721209 := rfl
  have hBridge15 : (q11EdgeS003G020082F01LogP4 * (q11EdgeS003G020082F01LogY ^ 2)) = N3.frac (2595498040324607016857024617679885599975416532656814678040812705813410835758350623687009219199085040498201) (1872282305320995698293633141534571126248398365344738671398985380450899844201930916557063475633050796698343237415586625049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1872282305320995698293633141534571126248398365344738671398985380450899844201930916557063475633050796698343237415586625049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1872282305320995698293633141534571126248398365344738671398985380450899844201930916557063475633050796698343237415586625049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2595498040324607016857024617679885599975416532656814678040812705813410835758350623687009219199085040498201 : Int) * 1872282305320995698293633141534571126248398365344738671398985380450899844201930916557063475633050796698343237415586625049 = (2595498040324607016857024617679885599975416532656814678040812705813410835758350623687009219199085040498201 : Int) * 1872282305320995698293633141534571126248398365344738671398985380450899844201930916557063475633050796698343237415586625049 := rfl
  have hBridge19 : (q11EdgeS003G020082F01LogP4 * (q11EdgeS003G020082F01LogY ^ 2)) = q11EdgeS003G020082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F01LogY ^ 2) 4 q11EdgeS003G020082F01LogP4 q11EdgeS003G020082F01LogP5 q11EdgeS003G020082F01LogP4_exact hBridge19
theorem q11EdgeS003G020082F01LogP6_exact : (q11EdgeS003G020082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G020082F01LogP6 := by
  have hBridge1 : q11EdgeS003G020082F01LogP6 = N3.frac (3140977651712553186827732392059853804889112209049344833226363735183180270705676794624495830727668474632901688247386085097370641) (2122489739368893545115290630866531605199847271155673225006588000322913150204329563175499665538250403184380197858374194414439941901106752198964241) := rfl
  have hBridge2 : q11EdgeS003G020082F01LogP5 = N3.frac (2595498040324607016857024617679885599975416532656814678040812705813410835758350623687009219199085040498201) (1872282305320995698293633141534571126248398365344738671398985380450899844201930916557063475633050796698343237415586625049) := rfl
  have hBridge3 : q11EdgeS003G020082F01LogY = N3.frac (-34787407979) (1064724219797) := rfl
  have hInt4 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34787407979 : Int) * (-34787407979 : Int) * (1133637664222330366721209 : Int) = (1210163753897392864441 : Int) * 1064724219797 * 1064724219797 := rfl
  have hBridge8 : (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) = N3.frac (1210163753897392864441) (1133637664222330366721209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F01LogY ^ 2) = (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) := pow_two q11EdgeS003G020082F01LogY
  have hBridge10 : (q11EdgeS003G020082F01LogY ^ 2) = N3.frac (1210163753897392864441) (1133637664222330366721209) := hBridge9.trans hBridge8
  have hInt11 : (1872282305320995698293633141534571126248398365344738671398985380450899844201930916557063475633050796698343237415586625049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2122489739368893545115290630866531605199847271155673225006588000322913150204329563175499665538250403184380197858374194414439941901106752198964241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2595498040324607016857024617679885599975416532656814678040812705813410835758350623687009219199085040498201 : Int) * (1210163753897392864441 : Int) * (2122489739368893545115290630866531605199847271155673225006588000322913150204329563175499665538250403184380197858374194414439941901106752198964241 : Int) = (3140977651712553186827732392059853804889112209049344833226363735183180270705676794624495830727668474632901688247386085097370641 : Int) * 1872282305320995698293633141534571126248398365344738671398985380450899844201930916557063475633050796698343237415586625049 * 1133637664222330366721209 := rfl
  have hBridge15 : (q11EdgeS003G020082F01LogP5 * (q11EdgeS003G020082F01LogY ^ 2)) = N3.frac (3140977651712553186827732392059853804889112209049344833226363735183180270705676794624495830727668474632901688247386085097370641) (2122489739368893545115290630866531605199847271155673225006588000322913150204329563175499665538250403184380197858374194414439941901106752198964241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2122489739368893545115290630866531605199847271155673225006588000322913150204329563175499665538250403184380197858374194414439941901106752198964241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2122489739368893545115290630866531605199847271155673225006588000322913150204329563175499665538250403184380197858374194414439941901106752198964241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3140977651712553186827732392059853804889112209049344833226363735183180270705676794624495830727668474632901688247386085097370641 : Int) * 2122489739368893545115290630866531605199847271155673225006588000322913150204329563175499665538250403184380197858374194414439941901106752198964241 = (3140977651712553186827732392059853804889112209049344833226363735183180270705676794624495830727668474632901688247386085097370641 : Int) * 2122489739368893545115290630866531605199847271155673225006588000322913150204329563175499665538250403184380197858374194414439941901106752198964241 := rfl
  have hBridge19 : (q11EdgeS003G020082F01LogP5 * (q11EdgeS003G020082F01LogY ^ 2)) = q11EdgeS003G020082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F01LogY ^ 2) 5 q11EdgeS003G020082F01LogP5 q11EdgeS003G020082F01LogP6 q11EdgeS003G020082F01LogP5_exact hBridge19
def q11EdgeS003G020082F01LogPositive : QI := ⟨((2976619944133 : Rat) / 1099511627776), ((2976619944135 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G020082F01LogPositive_exact : logPos q11EdgeS003G020082F01LogArgument q11EdgeS003G020082F01LogK = q11EdgeS003G020082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G020082F01LogArgument q11EdgeS003G020082F01LogK q11EdgeS003G020082F01LogDown q11EdgeS003G020082F01LogUp q11EdgeS003G020082F01LogY q11EdgeS003G020082F01LogH0 q11EdgeS003G020082F01LogP6 q11EdgeS003G020082F01LogPositive
    q11EdgeS003G020082F01LogDown_exact q11EdgeS003G020082F01LogUp_exact q11EdgeS003G020082F01LogY_exact q11EdgeS003G020082F01LogH0_exact q11EdgeS003G020082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F01LogDown = N3.frac (514968405909) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G020082F01LogUp = N3.frac (1029936811819) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G020082F01LogY = N3.frac (-34787407979) (1064724219797) := rfl
  have hBridge7 : q11EdgeS003G020082F01LogH0 = N3.frac (927109733156806764655237269718758848409005503149110626428263527491172704159163195524852638801583963028413109627026216248596) (926779741133892870655348405059612707492957190845645642342497763323195422879955803695746420438360144365679902520715379399255) := rfl
  have hBridge8 : q11EdgeS003G020082F01LogP6 = N3.frac (3140977651712553186827732392059853804889112209049344833226363735183180270705676794624495830727668474632901688247386085097370641) (2122489739368893545115290630866531605199847271155673225006588000322913150204329563175499665538250403184380197858374194414439941901106752198964241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (514968405909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514968405908 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G020082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1064724219797 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1064724219796 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-34787407979 : Int) * 1 < (0 : Int) * 1064724219797 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34787407978 rfl
  have hBridge16 : q11EdgeS003G020082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G020082F01LogY) = N3.frac (34787407979) (1064724219797) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-34787407979) (1064724219797))
  have hInt18 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (926779741133892870655348405059612707492957190845645642342497763323195422879955803695746420438360144365679902520715379399255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (986764836802449714821896466662304467260425620895450887197848838510506808578822425879795696668788539439848819674811695961170626438051235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-34787407979 : Int) * (927109733156806764655237269718758848409005503149110626428263527491172704159163195524852638801583963028413109627026216248596 : Int) * (986764836802449714821896466662304467260425620895450887197848838510506808578822425879795696668788539439848819674811695961170626438051235 : Int) = (-32251744528627660502928776180752526649120289495704280632564262907361107180733480233964395779845426953293059213547413509168587937947484 : Int) * 1064724219797 * 926779741133892870655348405059612707492957190845645642342497763323195422879955803695746420438360144365679902520715379399255 := rfl
  have hBridge22 : (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogH0) = N3.frac (-32251744528627660502928776180752526649120289495704280632564262907361107180733480233964395779845426953293059213547413509168587937947484) (986764836802449714821896466662304467260425620895450887197848838510506808578822425879795696668788539439848819674811695961170626438051235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (986764836802449714821896466662304467260425620895450887197848838510506808578822425879795696668788539439848819674811695961170626438051235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (986764836802449714821896466662304467260425620895450887197848838510506808578822425879795696668788539439848819674811695961170626438051235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-32251744528627660502928776180752526649120289495704280632564262907361107180733480233964395779845426953293059213547413509168587937947484 : Int) * (986764836802449714821896466662304467260425620895450887197848838510506808578822425879795696668788539439848819674811695961170626438051235 : Int) = (-64503489057255321005857552361505053298240578991408561265128525814722214361466960467928791559690853906586118427094827018337175875894968 : Int) * 1 * 986764836802449714821896466662304467260425620895450887197848838510506808578822425879795696668788539439848819674811695961170626438051235 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogH0)) = N3.frac (-64503489057255321005857552361505053298240578991408561265128525814722214361466960467928791559690853906586118427094827018337175875894968) (986764836802449714821896466662304467260425620895450887197848838510506808578822425879795696668788539439848819674811695961170626438051235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2122489739368893545115290630866531605199847271155673225006588000322913150204329563175499665538250403184380197858374194414439941901106752198964241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2259866231776683054994027237364271789385849414044783677025422238828836087913496265283495703175848108590909890501773954450792962411369895665850815610227279077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34787407979 : Int) * (3140977651712553186827732392059853804889112209049344833226363735183180270705676794624495830727668474632901688247386085097370641 : Int) * (2259866231776683054994027237364271789385849414044783677025422238828836087913496265283495703175848108590909890501773954450792962411369895665850815610227279077 : Int) = (109266471023045955745912935514019714497773011271309494456101230114467608375742040885915330570707927670511363285659689222609844428643744539 : Int) * 1064724219797 * 2122489739368893545115290630866531605199847271155673225006588000322913150204329563175499665538250403184380197858374194414439941901106752198964241 := rfl
  have hBridge32 : ((-q11EdgeS003G020082F01LogY) * q11EdgeS003G020082F01LogP6) = N3.frac (109266471023045955745912935514019714497773011271309494456101230114467608375742040885915330570707927670511363285659689222609844428643744539) (2259866231776683054994027237364271789385849414044783677025422238828836087913496265283495703175848108590909890501773954450792962411369895665850815610227279077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1064724219797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-34787407979 : Int) * (-34787407979 : Int) * (1133637664222330366721209 : Int) = (1210163753897392864441 : Int) * 1064724219797 * 1064724219797 := rfl
  have hBridge37 : (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) = N3.frac (1210163753897392864441) (1133637664222330366721209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G020082F01LogY ^ 2) = (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogY) := pow_two q11EdgeS003G020082F01LogY
  have hBridge39 : (q11EdgeS003G020082F01LogY ^ 2) = N3.frac (1210163753897392864441) (1133637664222330366721209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1133637664222330366721209 - (1210163753897392864441 : Int) * 1) * (1133637664222330366721209 : Int) = (1132427500468432973856768 : Int) * 1 * 1133637664222330366721209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G020082F01LogY ^ 2)) = N3.frac (1132427500468432973856768) (1133637664222330366721209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2259866231776683054994027237364271789385849414044783677025422238828836087913496265283495703175848108590909890501773954450792962411369895665850815610227279077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1133637664222330366721209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2257453813515836992792187939991537690391718980577565297392826838790477950146857742293498853446060413628014162674663794864003796080987032628023183049389768704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1132427500468432973856768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (109266471023045955745912935514019714497773011271309494456101230114467608375742040885915330570707927670511363285659689222609844428643744539 : Int) * 1133637664222330366721209 * (2257453813515836992792187939991537690391718980577565297392826838790477950146857742293498853446060413628014162674663794864003796080987032628023183049389768704 : Int) = (109266471023045955745912935514019714497773011271309494456101230114467608375742040885915330570707927670511363285659689222609844428643744539 : Int) * 2259866231776683054994027237364271789385849414044783677025422238828836087913496265283495703175848108590909890501773954450792962411369895665850815610227279077 * (1132427500468432973856768 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G020082F01LogY) * q11EdgeS003G020082F01LogP6) / ((1 : Rat) - (q11EdgeS003G020082F01LogY ^ 2))) = N3.frac (109266471023045955745912935514019714497773011271309494456101230114467608375742040885915330570707927670511363285659689222609844428643744539) (2257453813515836992792187939991537690391718980577565297392826838790477950146857742293498853446060413628014162674663794864003796080987032628023183049389768704) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2257453813515836992792187939991537690391718980577565297392826838790477950146857742293498853446060413628014162674663794864003796080987032628023183049389768704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1128726906757918496396093969995768845195859490288782648696413419395238975073428871146749426723030206814007081337331897432001898040493516314011591524694884352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (109266471023045955745912935514019714497773011271309494456101230114467608375742040885915330570707927670511363285659689222609844428643744539 : Int) * (1128726906757918496396093969995768845195859490288782648696413419395238975073428871146749426723030206814007081337331897432001898040493516314011591524694884352 : Int) = (109266471023045955745912935514019714497773011271309494456101230114467608375742040885915330570707927670511363285659689222609844428643744539 : Int) * 1 * 2257453813515836992792187939991537690391718980577565297392826838790477950146857742293498853446060413628014162674663794864003796080987032628023183049389768704 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G020082F01LogY) * q11EdgeS003G020082F01LogP6) / ((1 : Rat) - (q11EdgeS003G020082F01LogY ^ 2)))) = N3.frac (109266471023045955745912935514019714497773011271309494456101230114467608375742040885915330570707927670511363285659689222609844428643744539) (1128726906757918496396093969995768845195859490288782648696413419395238975073428871146749426723030206814007081337331897432001898040493516314011591524694884352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G020082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G020082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G020082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G020082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1029936811819 : Int) * 549755813888 - (514968405909 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G020082F01LogUp - q11EdgeS003G020082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1029936811818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (514968405909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1029936811818 : Int) = (1 : Int) * 1099511627776 * (514968405909 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G020082F01LogUp - q11EdgeS003G020082F01LogDown) / q11EdgeS003G020082F01LogDown) = N3.frac (1) (1029936811818) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (986764836802449714821896466662304467260425620895450887197848838510506808578822425879795696668788539439848819674811695961170626438051235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1128726906757918496396093969995768845195859490288782648696413419395238975073428871146749426723030206814007081337331897432001898040493516314011591524694884352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (186239939615056551905355505049301859457316815897649137034908214200214430887115763739213655409299984124311168420659763076280313176681430191811912601574655918080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-64503489057255321005857552361505053298240578991408561265128525814722214361466960467928791559690853906586118427094827018337175875894968 : Int) * 1128726906757918496396093969995768845195859490288782648696413419395238975073428871146749426723030206814007081337331897432001898040493516314011591524694884352 - (109266471023045955745912935514019714497773011271309494456101230114467608375742040885915330570707927670511363285659689222609844428643744539 : Int) * 986764836802449714821896466662304467260425620895450887197848838510506808578822425879795696668788539439848819674811695961170626438051235) * (186239939615056551905355505049301859457316815897649137034908214200214430887115763739213655409299984124311168420659763076280313176681430191811912601574655918080 : Int) = (-12174254147433426889960360373520581744516114286225514575879242169672611117976592506055258497209519118024406238913964812047726828778121795336635063529325172839 : Int) * 986764836802449714821896466662304467260425620895450887197848838510506808578822425879795696668788539439848819674811695961170626438051235 * 1128726906757918496396093969995768845195859490288782648696413419395238975073428871146749426723030206814007081337331897432001898040493516314011591524694884352 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082F01LogY) * q11EdgeS003G020082F01LogP6) / ((1 : Rat) - (q11EdgeS003G020082F01LogY ^ 2))))) = N3.frac (-12174254147433426889960360373520581744516114286225514575879242169672611117976592506055258497209519118024406238913964812047726828778121795336635063529325172839) (186239939615056551905355505049301859457316815897649137034908214200214430887115763739213655409299984124311168420659763076280313176681430191811912601574655918080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G020082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (186239939615056551905355505049301859457316815897649137034908214200214430887115763739213655409299984124311168420659763076280313176681430191811912601574655918080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17761224709993033590827513222627817102176362600102342322817632122060244644843651174470296421937940990859143106523491199138671224277632731610480556638208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12174254147433426889960360373520581744516114286225514575879242169672611117976592506055258497209519118024406238913964812047726828778121795336635063529325172839 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 186239939615056551905355505049301859457316815897649137034908214200214430887115763739213655409299984124311168420659763076280313176681430191811912601574655918080) * (17761224709993033590827513222627817102176362600102342322817632122060244644843651174470296421937940990859143106523491199138671224277632731610480556638208000000000000000000000 : Int) = (48083543973912261346735741408392566142914614970450974084326458102879008985805139363747781435317195573706455102316849634580620770175451805927151932639241057370374742078634569 : Int) * 186239939615056551905355505049301859457316815897649137034908214200214430887115763739213655409299984124311168420659763076280313176681430191811912601574655918080 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082F01LogY) * q11EdgeS003G020082F01LogP6) / ((1 : Rat) - (q11EdgeS003G020082F01LogY ^ 2))))) + ((q11EdgeS003G020082F01LogK : Rat) * L2.lo)) = N3.frac (48083543973912261346735741408392566142914614970450974084326458102879008985805139363747781435317195573706455102316849634580620770175451805927151932639241057370374742078634569) (17761224709993033590827513222627817102176362600102342322817632122060244644843651174470296421937940990859143106523491199138671224277632731610480556638208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (986764836802449714821896466662304467260425620895450887197848838510506808578822425879795696668788539439848819674811695961170626438051235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1128726906757918496396093969995768845195859490288782648696413419395238975073428871146749426723030206814007081337331897432001898040493516314011591524694884352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (186239939615056551905355505049301859457316815897649137034908214200214430887115763739213655409299984124311168420659763076280313176681430191811912601574655918080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-64503489057255321005857552361505053298240578991408561265128525814722214361466960467928791559690853906586118427094827018337175875894968 : Int) * 1128726906757918496396093969995768845195859490288782648696413419395238975073428871146749426723030206814007081337331897432001898040493516314011591524694884352 + (109266471023045955745912935514019714497773011271309494456101230114467608375742040885915330570707927670511363285659689222609844428643744539 : Int) * 986764836802449714821896466662304467260425620895450887197848838510506808578822425879795696668788539439848819674811695961170626438051235) * (186239939615056551905355505049301859457316815897649137034908214200214430887115763739213655409299984124311168420659763076280313176681430191811912601574655918080 : Int) = (-12174254147433426853902424935915416348364845566599008791614148450140477947463186568280947733214645625672347150580348680778976944510424351875386402076889474969 : Int) * 986764836802449714821896466662304467260425620895450887197848838510506808578822425879795696668788539439848819674811695961170626438051235 * 1128726906757918496396093969995768845195859490288782648696413419395238975073428871146749426723030206814007081337331897432001898040493516314011591524694884352 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082F01LogY) * q11EdgeS003G020082F01LogP6) / ((1 : Rat) - (q11EdgeS003G020082F01LogY ^ 2))))) = N3.frac (-12174254147433426853902424935915416348364845566599008791614148450140477947463186568280947733214645625672347150580348680778976944510424351875386402076889474969) (186239939615056551905355505049301859457316815897649137034908214200214430887115763739213655409299984124311168420659763076280313176681430191811912601574655918080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (186239939615056551905355505049301859457316815897649137034908214200214430887115763739213655409299984124311168420659763076280313176681430191811912601574655918080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1029936811818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (186239939615056551905355505049301859457316815897649137034908214200214430887115763739213655409299984124311168420659763076280313176681430191811912601574655918080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12174254147433426853902424935915416348364845566599008791614148450140477947463186568280947733214645625672347150580348680778976944510424351875386402076889474969 : Int) * 1029936811818 + (1 : Int) * 186239939615056551905355505049301859457316815897649137034908214200214430887115763739213655409299984124311168420659763076280313176681430191811912601574655918080) * (186239939615056551905355505049301859457316815897649137034908214200214430887115763739213655409299984124311168420659763076280313176681430191811912601574655918080 : Int) = (-12174254147252600285244961523100714618700310016182870945991259669524416258163806852217742418767921079779910545958108388952309527374999365147823179706866624409 : Int) * 186239939615056551905355505049301859457316815897649137034908214200214430887115763739213655409299984124311168420659763076280313176681430191811912601574655918080 * 1029936811818 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082F01LogY) * q11EdgeS003G020082F01LogP6) / ((1 : Rat) - (q11EdgeS003G020082F01LogY ^ 2))))) + ((q11EdgeS003G020082F01LogUp - q11EdgeS003G020082F01LogDown) / q11EdgeS003G020082F01LogDown)) = N3.frac (-12174254147252600285244961523100714618700310016182870945991259669524416258163806852217742418767921079779910545958108388952309527374999365147823179706866624409) (186239939615056551905355505049301859457316815897649137034908214200214430887115763739213655409299984124311168420659763076280313176681430191811912601574655918080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G020082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (186239939615056551905355505049301859457316815897649137034908214200214430887115763739213655409299984124311168420659763076280313176681430191811912601574655918080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17761224709993033590827513222627817102176362600102342322817632122060244644843651174470296421937940990859143106523491199138671224277632731610480556638208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12174254147252600285244961523100714618700310016182870945991259669524416258163806852217742418767921079779910545958108388952309527374999365147823179706866624409 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 186239939615056551905355505049301859457316815897649137034908214200214430887115763739213655409299984124311168420659763076280313176681430191811912601574655918080) * (17761224709993033590827513222627817102176362600102342322817632122060244644843651174470296421937940990859143106523491199138671224277632731610480556638208000000000000000000000 : Int) = (48083543973929506315670788425383236664978559433250032146662163837488497607321597733063727423208398604598002335382746275319361879554815960980665758678477533238337355223156151 : Int) * 186239939615056551905355505049301859457316815897649137034908214200214430887115763739213655409299984124311168420659763076280313176681430191811912601574655918080 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082F01LogY) * q11EdgeS003G020082F01LogP6) / ((1 : Rat) - (q11EdgeS003G020082F01LogY ^ 2))))) + ((q11EdgeS003G020082F01LogUp - q11EdgeS003G020082F01LogDown) / q11EdgeS003G020082F01LogDown)) + ((q11EdgeS003G020082F01LogK : Rat) * L2.hi)) = N3.frac (48083543973929506315670788425383236664978559433250032146662163837488497607321597733063727423208398604598002335382746275319361879554815960980665758678477533238337355223156151) (17761224709993033590827513222627817102176362600102342322817632122060244644843651174470296421937940990859143106523491199138671224277632731610480556638208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17761224709993033590827513222627817102176362600102342322817632122060244644843651174470296421937940990859143106523491199138671224277632731610480556638208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2976619944133 : Int) * 17761224709993033590827513222627817102176362600102342322817632122060244644843651174470296421937940990859143106523491199138671224277632731610480556638208000000000000000000000 ≤ (48083543973912261346735741408392566142914614970450974084326458102879008985805139363747781435317195573706455102316849634580620770175451805927151932639241057370374742078634569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2023378406356190082185453281847759711063831234713458966852390369518274309342558517419652325133417734853529597700404791023953403320848714130799509318470781995656752654188544 rfl
  have hInt115 : (48083543973912261346735741408392566142914614970450974084326458102879008985805139363747781435317195573706455102316849634580620770175451805927151932639241057370374742078634569 : Int) * 1099511627776 < ((2976619944133 : Int)+1) * 17761224709993033590827513222627817102176362600102342322817632122060244644843651174470296421937940990859143106523491199138671224277632731610480556638208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15737846303636843508642059940780057391112531365388883355965241752541970335501092657050644096804523256005613508823086408114717820956784017479681047319737218004343247345811455 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082F01LogY) * q11EdgeS003G020082F01LogP6) / ((1 : Rat) - (q11EdgeS003G020082F01LogY ^ 2))))) + ((q11EdgeS003G020082F01LogK : Rat) * L2.lo))) = N3.frac (2976619944133) 1099511627776 := root129_rdn_cert (2976619944133 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17761224709993033590827513222627817102176362600102342322817632122060244644843651174470296421937940990859143106523491199138671224277632731610480556638208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2976619944135 : Int)-1) * 17761224709993033590827513222627817102176362600102342322817632122060244644843651174470296421937940990859143106523491199138671224277632731610480556638208000000000000000000000 < (48083543973929506315670788425383236664978559433250032146662163837488497607321597733063727423208398604598002335382746275319361879554815960980665758678477533238337355223156151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3223197561083255357863214779447242060341675952879405470251452185969548885613252122502385989665387491467253022800425910638025405799059239442911378457578009239155314236850175 rfl
  have hInt119 : (48083543973929506315670788425383236664978559433250032146662163837488497607321597733063727423208398604598002335382746275319361879554815960980665758678477533238337355223156151 : Int) * 1099511627776 ≤ (2976619944135 : Int) * 17761224709993033590827513222627817102176362600102342322817632122060244644843651174470296421937940990859143106523491199138671224277632731610480556638208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14538027148909778232964298443180575041834686647222936852566179936090695759230399051967910432272553499391890083723065288500645818478573492167569178180629990760844685763149824 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082F01LogY) * q11EdgeS003G020082F01LogP6) / ((1 : Rat) - (q11EdgeS003G020082F01LogY ^ 2))))) + ((q11EdgeS003G020082F01LogUp - q11EdgeS003G020082F01LogDown) / q11EdgeS003G020082F01LogDown)) + ((q11EdgeS003G020082F01LogK : Rat) * L2.hi))) = N3.frac (2976619944135) 1099511627776 := root129_rup_cert (2976619944135 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G020082F01LogPositive.lo = N3.frac (2976619944133) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G020082F01LogPositive.hi = N3.frac (2976619944135) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2976619944133 : Int) * 1099511627776 = (2976619944133 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082F01LogY) * q11EdgeS003G020082F01LogP6) / ((1 : Rat) - (q11EdgeS003G020082F01LogY ^ 2))))) + ((q11EdgeS003G020082F01LogK : Rat) * L2.lo))) = q11EdgeS003G020082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2976619944135 : Int) * 1099511627776 = (2976619944135 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G020082F01LogY * q11EdgeS003G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082F01LogY) * q11EdgeS003G020082F01LogP6) / ((1 : Rat) - (q11EdgeS003G020082F01LogY ^ 2))))) + ((q11EdgeS003G020082F01LogUp - q11EdgeS003G020082F01LogDown) / q11EdgeS003G020082F01LogDown)) + ((q11EdgeS003G020082F01LogK : Rat) * L2.hi))) = q11EdgeS003G020082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G020082F01LogValue : QI := ⟨((2976619944133 : Rat) / 1099511627776), ((2976619944135 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G020082F01LogValue_exact : logI q11EdgeS003G020082F01LogArgument = q11EdgeS003G020082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G020082F01LogArgument q11EdgeS003G020082F01LogK q11EdgeS003G020082F01LogPositive q11EdgeS003G020082F01LogValue q11EdgeS003G020082F01LogK_exact q11EdgeS003G020082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F01LogArgument = N3.frac (24310328859827405960730544173237148328524361) (1622034535864611819557033574258384025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1622034535864611819557033574258384025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1622034535864611819557033574258384024999999 rfl
  have hInt7 : (0 : Int) * 1622034535864611819557033574258384025000000 < (24310328859827405960730544173237148328524361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24310328859827405960730544173237148328524360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G020082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082F01LogPositive.lo = N3.frac (2976619944133) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G020082F01LogPositive.hi = N3.frac (2976619944135) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G020082F01LogValue.lo = N3.frac (2976619944133) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G020082F01LogValue.hi = N3.frac (2976619944135) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2976619944133 : Int) * 1099511627776 = (2976619944133 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G020082F01LogPositive.lo = q11EdgeS003G020082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2976619944135 : Int) * 1099511627776 = (2976619944135 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G020082F01LogPositive.hi = q11EdgeS003G020082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G020082F01AtanMagnitude : Rat := ((4914843397068719354269 : Rat) / 393247049725000000000)
def q11EdgeS003G020082F01AtanReduced : Rat := ((393247049725000000000 : Rat) / 4914843397068719354269)
def q11EdgeS003G020082F01AtanRatio : Rat := ((393247049725000000000 : Rat) / 4914843397068719354269)
def q11EdgeS003G020082F01AtanDown : Rat := ((87974258553 : Rat) / 1099511627776)
def q11EdgeS003G020082F01AtanUp : Rat := ((43987129277 : Rat) / 549755813888)
def q11EdgeS003G020082F01AtanIndex : Nat := 0
theorem q11EdgeS003G020082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G020082F01AtanArgument = q11EdgeS003G020082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G020082F01AtanArgument = N3.frac (4914843397068719354269) (393247049725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (0 : Int) * 393247049725000000000 ≤ (4914843397068719354269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4914843397068719354269 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G020082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G020082F01AtanMagnitude = N3.frac (4914843397068719354269) (393247049725000000000) := rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4914843397068719354269 : Int) * 393247049725000000000 = (4914843397068719354269 : Int) * 393247049725000000000 := rfl
  have hBridge11 : q11EdgeS003G020082F01AtanArgument = q11EdgeS003G020082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G020082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G020082F01AtanMagnitude = q11EdgeS003G020082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G020082F01AtanMagnitude = N3.frac (4914843397068719354269) (393247049725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (1 : Int) * 393247049725000000000 < (4914843397068719354269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4521596347343719354268 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G020082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4914843397068719354269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4914843397068719354269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 393247049725000000000 * (4914843397068719354269 : Int) = (393247049725000000000 : Int) * 1 * (4914843397068719354269 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G020082F01AtanMagnitude) = N3.frac (393247049725000000000) (4914843397068719354269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G020082F01AtanReduced = N3.frac (393247049725000000000) (4914843397068719354269) := rfl
  have hInt14 : (4914843397068719354269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4914843397068719354269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (393247049725000000000 : Int) * 4914843397068719354269 = (393247049725000000000 : Int) * 4914843397068719354269 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G020082F01AtanMagnitude) = q11EdgeS003G020082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G020082F01AtanIndex_exact : atIdx q11EdgeS003G020082F01AtanReduced = q11EdgeS003G020082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G020082F01AtanReduced = N3.frac (393247049725000000000) (4914843397068719354269) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4914843397068719354269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4914843397068719354268 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (393247049725000000000 : Int) * 8 < (1 : Int) * 4914843397068719354269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1768866999268719354268 rfl
  have hBridge13 : q11EdgeS003G020082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G020082F01AtanIndex]
theorem q11EdgeS003G020082F01AtanRatio_exact : (q11EdgeS003G020082F01AtanReduced - (q11EdgeS003G020082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G020082F01AtanReduced * ((q11EdgeS003G020082F01AtanIndex : Rat) / 4)) = q11EdgeS003G020082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G020082F01AtanReduced = N3.frac (393247049725000000000) (4914843397068719354269) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G020082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G020082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G020082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G020082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4914843397068719354269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4914843397068719354269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((393247049725000000000 : Int) * 1 - (0 : Int) * 4914843397068719354269) * (4914843397068719354269 : Int) = (393247049725000000000 : Int) * 4914843397068719354269 * 1 := rfl
  have hBridge16 : (q11EdgeS003G020082F01AtanReduced - ((q11EdgeS003G020082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (393247049725000000000) (4914843397068719354269) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4914843397068719354269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (393247049725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4914843397068719354269 * 1 := rfl
  have hBridge22 : (q11EdgeS003G020082F01AtanReduced * ((q11EdgeS003G020082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G020082F01AtanReduced * ((q11EdgeS003G020082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4914843397068719354269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4914843397068719354269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (393247049725000000000 : Int) * 1 * (4914843397068719354269 : Int) = (393247049725000000000 : Int) * 4914843397068719354269 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082F01AtanReduced - ((q11EdgeS003G020082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082F01AtanReduced * ((q11EdgeS003G020082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (393247049725000000000) (4914843397068719354269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G020082F01AtanRatio = N3.frac (393247049725000000000) (4914843397068719354269) := rfl
  have hInt35 : (4914843397068719354269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4914843397068719354269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (393247049725000000000 : Int) * 4914843397068719354269 = (393247049725000000000 : Int) * 4914843397068719354269 := rfl
  have hBridge38 : ((q11EdgeS003G020082F01AtanReduced - ((q11EdgeS003G020082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082F01AtanReduced * ((q11EdgeS003G020082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G020082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G020082F01AtanDown_exact : rdn q11EdgeS003G020082F01AtanRatio = q11EdgeS003G020082F01AtanDown := by
  have hBridge1 : q11EdgeS003G020082F01AtanRatio = N3.frac (393247049725000000000) (4914843397068719354269) := rfl
  have hInt2 : 0 < (4914843397068719354269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (87974258553 : Int) * 4914843397068719354269 ≤ (393247049725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16004380543789687243 rfl
  have hInt4 : (393247049725000000000 : Int) * 1099511627776 < ((87974258553 : Int)+1) * 4914843397068719354269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4898839016524929667025 rfl
  have hBridge5 : (rdn q11EdgeS003G020082F01AtanRatio) = N3.frac (87974258553) 1099511627776 := root129_rdn_cert (87974258553 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082F01AtanDown = N3.frac (87974258553) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87974258553 : Int) * 1099511627776 = (87974258553 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G020082F01AtanRatio) = q11EdgeS003G020082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G020082F01AtanUp_exact : rup q11EdgeS003G020082F01AtanRatio = q11EdgeS003G020082F01AtanUp := by
  have hBridge1 : q11EdgeS003G020082F01AtanRatio = N3.frac (393247049725000000000) (4914843397068719354269) := rfl
  have hInt2 : 0 < (4914843397068719354269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((87974258554 : Int)-1) * 4914843397068719354269 < (393247049725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16004380543789687242 rfl
  have hInt4 : (393247049725000000000 : Int) * 1099511627776 ≤ (87974258554 : Int) * 4914843397068719354269 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4898839016524929667026 rfl
  have hBridge5 : (rup q11EdgeS003G020082F01AtanRatio) = N3.frac (87974258554) 1099511627776 := root129_rup_cert (87974258554 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082F01AtanUp = N3.frac (43987129277) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87974258554 : Int) * 549755813888 = (43987129277 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G020082F01AtanRatio) = q11EdgeS003G020082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G020082F01AtanH0 : Rat := ((992052784444286921481592282980262982539643951264627768030113999276393037882471262466261926256822108104596224385142552950797 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G020082F01AtanH1 : Rat := ((819210581594367922718786000103462960972387910910814062090382790655289647047056614912907675979854121 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G020082F01AtanH2 : Rat := ((135428186811540024842626720003294061744104645054757870096986124141755046957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G020082F01AtanH3 : Rat := ((15996887718724268784326260662053722642066001290151 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G020082F01AtanH4 : Rat := ((13228528784249370078883655 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G020082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082F01AtanP1 : Rat := ((7739470167950093653809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G020082F01AtanP2 : Rat := ((59899398480589450868924240783214135940208481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G020082F01AtanP3 : Rat := ((463589607618677221938335883264927641340861244750177828270499754129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G020082F01AtanP4 : Rat := ((3587937938336441815364498147537297190191541880934025809879962325526250216149857744327361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G020082F01AtanP5 : Rat := ((27768738638211254104418856183287465123435686045753350072998039284875119900823625350120118305942844355500568049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G020082F01AtanP6 : Rat := ((214915324292039109739251325658908279391619544634800916080905992813641988808032371222890073412720562794853573079224620607849452548641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G020082F01AtanH6_exact : hsum (-q11EdgeS003G020082F01AtanDown ^ 2) 6 0 = q11EdgeS003G020082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G020082F01AtanDown = N3.frac (87974258553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87974258553 : Int) * (87974258553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7739470167950093653809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F01AtanDown ^ 2) = (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) := pow_two q11EdgeS003G020082F01AtanDown
  have hBridge8 : (q11EdgeS003G020082F01AtanDown ^ 2) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F01AtanDown ^ 2)) = N3.frac (-7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G020082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G020082F01AtanH5_exact : hsum (-q11EdgeS003G020082F01AtanDown ^ 2) 5 1 = q11EdgeS003G020082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G020082F01AtanDown = N3.frac (87974258553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87974258553 : Int) * (87974258553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7739470167950093653809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F01AtanDown ^ 2) = (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) := pow_two q11EdgeS003G020082F01AtanDown
  have hBridge8 : (q11EdgeS003G020082F01AtanDown ^ 2) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F01AtanDown ^ 2)) = N3.frac (-7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7739470167950093653809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F01AtanDown ^ 2)) * q11EdgeS003G020082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082F01AtanDown ^ 2)) * q11EdgeS003G020082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082F01AtanDown ^ 2)) * q11EdgeS003G020082F01AtanH6)) = q11EdgeS003G020082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F01AtanDown ^ 2) 5 0 q11EdgeS003G020082F01AtanH6 q11EdgeS003G020082F01AtanH5 q11EdgeS003G020082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5167976bac980a31 : q11EdgeS003G020082F01AtanH4 = N3.frac (13228528784249370078883655) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G020082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F01AtanH4_exact : hsum (-q11EdgeS003G020082F01AtanDown ^ 2) 4 2 = q11EdgeS003G020082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G020082F01AtanDown = N3.frac (87974258553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87974258553 : Int) * (87974258553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7739470167950093653809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F01AtanDown ^ 2) = (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) := pow_two q11EdgeS003G020082F01AtanDown
  have hBridge8 : (q11EdgeS003G020082F01AtanDown ^ 2) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F01AtanDown ^ 2)) = N3.frac (-7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F01AtanH4 = N3.frac (13228528784249370078883655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5167976bac980a31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7739470167950093653809 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7739470167950093653809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F01AtanDown ^ 2)) * q11EdgeS003G020082F01AtanH5) = N3.frac (-7739470167950093653809) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7739470167950093653809 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13228528784249370078883655 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082F01AtanDown ^ 2)) * q11EdgeS003G020082F01AtanH5)) = N3.frac (13228528784249370078883655) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13228528784249370078883655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13228528784249370078883655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082F01AtanDown ^ 2)) * q11EdgeS003G020082F01AtanH5)) = q11EdgeS003G020082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F01AtanDown ^ 2) 4 1 q11EdgeS003G020082F01AtanH5 q11EdgeS003G020082F01AtanH4 q11EdgeS003G020082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bb8169ec026a3bfd : q11EdgeS003G020082F01AtanH3 = N3.frac (15996887718724268784326260662053722642066001290151) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G020082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F01AtanH3_exact : hsum (-q11EdgeS003G020082F01AtanDown ^ 2) 3 3 = q11EdgeS003G020082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G020082F01AtanDown = N3.frac (87974258553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87974258553 : Int) * (87974258553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7739470167950093653809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F01AtanDown ^ 2) = (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) := pow_two q11EdgeS003G020082F01AtanDown
  have hBridge8 : (q11EdgeS003G020082F01AtanDown ^ 2) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F01AtanDown ^ 2)) = N3.frac (-7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F01AtanH3 = N3.frac (15996887718724268784326260662053722642066001290151) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bb8169ec026a3bfd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F01AtanH4 = N3.frac (13228528784249370078883655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5167976bac980a31
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7739470167950093653809 : Int) * (13228528784249370078883655 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-11375755987951902273467499689341510592750954655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F01AtanDown ^ 2)) * q11EdgeS003G020082F01AtanH4) = N3.frac (-11375755987951902273467499689341510592750954655) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-11375755987951902273467499689341510592750954655 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15996887718724268784326260662053722642066001290151 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082F01AtanDown ^ 2)) * q11EdgeS003G020082F01AtanH4)) = N3.frac (15996887718724268784326260662053722642066001290151) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15996887718724268784326260662053722642066001290151 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15996887718724268784326260662053722642066001290151 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082F01AtanDown ^ 2)) * q11EdgeS003G020082F01AtanH4)) = q11EdgeS003G020082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F01AtanDown ^ 2) 3 2 q11EdgeS003G020082F01AtanH4 q11EdgeS003G020082F01AtanH3 q11EdgeS003G020082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_391be00a3773b069 : q11EdgeS003G020082F01AtanH2 = N3.frac (135428186811540024842626720003294061744104645054757870096986124141755046957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G020082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F01AtanH2_exact : hsum (-q11EdgeS003G020082F01AtanDown ^ 2) 2 4 = q11EdgeS003G020082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G020082F01AtanDown = N3.frac (87974258553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87974258553 : Int) * (87974258553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7739470167950093653809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F01AtanDown ^ 2) = (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) := pow_two q11EdgeS003G020082F01AtanDown
  have hBridge8 : (q11EdgeS003G020082F01AtanDown ^ 2) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F01AtanDown ^ 2)) = N3.frac (-7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F01AtanH2 = N3.frac (135428186811540024842626720003294061744104645054757870096986124141755046957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_391be00a3773b069
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F01AtanH3 = N3.frac (15996887718724268784326260662053722642066001290151) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bb8169ec026a3bfd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7739470167950093653809 : Int) * (15996887718724268784326260662053722642066001290151 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-123807435279113707057437510782132794922323000932957935675510671555335159 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F01AtanDown ^ 2)) * q11EdgeS003G020082F01AtanH3) = N3.frac (-123807435279113707057437510782132794922323000932957935675510671555335159) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-123807435279113707057437510782132794922323000932957935675510671555335159 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135428186811540024842626720003294061744104645054757870096986124141755046957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082F01AtanDown ^ 2)) * q11EdgeS003G020082F01AtanH3)) = N3.frac (135428186811540024842626720003294061744104645054757870096986124141755046957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135428186811540024842626720003294061744104645054757870096986124141755046957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135428186811540024842626720003294061744104645054757870096986124141755046957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082F01AtanDown ^ 2)) * q11EdgeS003G020082F01AtanH3)) = q11EdgeS003G020082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F01AtanDown ^ 2) 2 3 q11EdgeS003G020082F01AtanH3 q11EdgeS003G020082F01AtanH2 q11EdgeS003G020082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_292bdf14b389b0b3 : q11EdgeS003G020082F01AtanH1 = N3.frac (819210581594367922718786000103462960972387910910814062090382790655289647047056614912907675979854121) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G020082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F01AtanH1_exact : hsum (-q11EdgeS003G020082F01AtanDown ^ 2) 1 5 = q11EdgeS003G020082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G020082F01AtanDown = N3.frac (87974258553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87974258553 : Int) * (87974258553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7739470167950093653809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F01AtanDown ^ 2) = (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) := pow_two q11EdgeS003G020082F01AtanDown
  have hBridge8 : (q11EdgeS003G020082F01AtanDown ^ 2) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F01AtanDown ^ 2)) = N3.frac (-7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F01AtanH1 = N3.frac (819210581594367922718786000103462960972387910910814062090382790655289647047056614912907675979854121) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_292bdf14b389b0b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F01AtanH2 = N3.frac (135428186811540024842626720003294061744104645054757870096986124141755046957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_391be00a3773b069
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7739470167950093653809 : Int) * (135428186811540024842626720003294061744104645054757870096986124141755046957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1048142411727486334432452257271534383217776732165751446409409452088315792829998948644242496909213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F01AtanDown ^ 2)) * q11EdgeS003G020082F01AtanH2) = N3.frac (-1048142411727486334432452257271534383217776732165751446409409452088315792829998948644242496909213) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1048142411727486334432452257271534383217776732165751446409409452088315792829998948644242496909213 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819210581594367922718786000103462960972387910910814062090382790655289647047056614912907675979854121 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082F01AtanDown ^ 2)) * q11EdgeS003G020082F01AtanH2)) = N3.frac (819210581594367922718786000103462960972387910910814062090382790655289647047056614912907675979854121) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819210581594367922718786000103462960972387910910814062090382790655289647047056614912907675979854121 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819210581594367922718786000103462960972387910910814062090382790655289647047056614912907675979854121 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082F01AtanDown ^ 2)) * q11EdgeS003G020082F01AtanH2)) = q11EdgeS003G020082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F01AtanDown ^ 2) 1 4 q11EdgeS003G020082F01AtanH2 q11EdgeS003G020082F01AtanH1 q11EdgeS003G020082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e0ef14a619947204 : q11EdgeS003G020082F01AtanH0 = N3.frac (992052784444286921481592282980262982539643951264627768030113999276393037882471262466261926256822108104596224385142552950797) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G020082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F01AtanH0_exact : hsum (-q11EdgeS003G020082F01AtanDown ^ 2) 0 6 = q11EdgeS003G020082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G020082F01AtanDown = N3.frac (87974258553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87974258553 : Int) * (87974258553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7739470167950093653809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F01AtanDown ^ 2) = (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) := pow_two q11EdgeS003G020082F01AtanDown
  have hBridge8 : (q11EdgeS003G020082F01AtanDown ^ 2) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F01AtanDown ^ 2)) = N3.frac (-7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F01AtanH0 = N3.frac (992052784444286921481592282980262982539643951264627768030113999276393037882471262466261926256822108104596224385142552950797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e0ef14a619947204
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F01AtanH1 = N3.frac (819210581594367922718786000103462960972387910910814062090382790655289647047056614912907675979854121) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_292bdf14b389b0b3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7739470167950093653809 : Int) * (819210581594367922718786000103462960972387910910814062090382790655289647047056614912907675979854121 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2113418619172885535936598240896589077292778974623284409689852991756296594012597466151534756030956998226496824365231998963 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F01AtanDown ^ 2)) * q11EdgeS003G020082F01AtanH1) = N3.frac (-2113418619172885535936598240896589077292778974623284409689852991756296594012597466151534756030956998226496824365231998963) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2113418619172885535936598240896589077292778974623284409689852991756296594012597466151534756030956998226496824365231998963 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992052784444286921481592282980262982539643951264627768030113999276393037882471262466261926256822108104596224385142552950797 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082F01AtanDown ^ 2)) * q11EdgeS003G020082F01AtanH1)) = N3.frac (992052784444286921481592282980262982539643951264627768030113999276393037882471262466261926256822108104596224385142552950797) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992052784444286921481592282980262982539643951264627768030113999276393037882471262466261926256822108104596224385142552950797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992052784444286921481592282980262982539643951264627768030113999276393037882471262466261926256822108104596224385142552950797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082F01AtanDown ^ 2)) * q11EdgeS003G020082F01AtanH1)) = q11EdgeS003G020082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F01AtanDown ^ 2) 0 5 q11EdgeS003G020082F01AtanH1 q11EdgeS003G020082F01AtanH0 q11EdgeS003G020082F01AtanH1_exact hBridge33
theorem q11EdgeS003G020082F01AtanP0_exact : (q11EdgeS003G020082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G020082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G020082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2596b9c8639cbf5c : q11EdgeS003G020082F01AtanP1 = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G020082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F01AtanP1_exact : (q11EdgeS003G020082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G020082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G020082F01AtanP1 = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2596b9c8639cbf5c
  have hBridge2 : q11EdgeS003G020082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082F01AtanDown = N3.frac (87974258553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87974258553 : Int) * (87974258553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7739470167950093653809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F01AtanDown ^ 2) = (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) := pow_two q11EdgeS003G020082F01AtanDown
  have hBridge10 : (q11EdgeS003G020082F01AtanDown ^ 2) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7739470167950093653809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7739470167950093653809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F01AtanP0 * (q11EdgeS003G020082F01AtanDown ^ 2)) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7739470167950093653809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7739470167950093653809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F01AtanP0 * (q11EdgeS003G020082F01AtanDown ^ 2)) = q11EdgeS003G020082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F01AtanDown ^ 2) 0 q11EdgeS003G020082F01AtanP0 q11EdgeS003G020082F01AtanP1 q11EdgeS003G020082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b7d46f0a643627c3 : q11EdgeS003G020082F01AtanP2 = N3.frac (59899398480589450868924240783214135940208481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G020082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F01AtanP2_exact : (q11EdgeS003G020082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G020082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G020082F01AtanP2 = N3.frac (59899398480589450868924240783214135940208481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b7d46f0a643627c3
  have hBridge2 : q11EdgeS003G020082F01AtanP1 = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2596b9c8639cbf5c
  have hBridge3 : q11EdgeS003G020082F01AtanDown = N3.frac (87974258553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87974258553 : Int) * (87974258553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7739470167950093653809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F01AtanDown ^ 2) = (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) := pow_two q11EdgeS003G020082F01AtanDown
  have hBridge10 : (q11EdgeS003G020082F01AtanDown ^ 2) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7739470167950093653809 : Int) * (7739470167950093653809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (59899398480589450868924240783214135940208481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F01AtanP1 * (q11EdgeS003G020082F01AtanDown ^ 2)) = N3.frac (59899398480589450868924240783214135940208481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59899398480589450868924240783214135940208481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (59899398480589450868924240783214135940208481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F01AtanP1 * (q11EdgeS003G020082F01AtanDown ^ 2)) = q11EdgeS003G020082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F01AtanDown ^ 2) 1 q11EdgeS003G020082F01AtanP1 q11EdgeS003G020082F01AtanP2 q11EdgeS003G020082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bf61e8dab27eb867 : q11EdgeS003G020082F01AtanP3 = N3.frac (463589607618677221938335883264927641340861244750177828270499754129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G020082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F01AtanP3_exact : (q11EdgeS003G020082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G020082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G020082F01AtanP3 = N3.frac (463589607618677221938335883264927641340861244750177828270499754129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bf61e8dab27eb867
  have hBridge2 : q11EdgeS003G020082F01AtanP2 = N3.frac (59899398480589450868924240783214135940208481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b7d46f0a643627c3
  have hBridge3 : q11EdgeS003G020082F01AtanDown = N3.frac (87974258553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87974258553 : Int) * (87974258553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7739470167950093653809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F01AtanDown ^ 2) = (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) := pow_two q11EdgeS003G020082F01AtanDown
  have hBridge10 : (q11EdgeS003G020082F01AtanDown ^ 2) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59899398480589450868924240783214135940208481 : Int) * (7739470167950093653809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (463589607618677221938335883264927641340861244750177828270499754129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F01AtanP2 * (q11EdgeS003G020082F01AtanDown ^ 2)) = N3.frac (463589607618677221938335883264927641340861244750177828270499754129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (463589607618677221938335883264927641340861244750177828270499754129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (463589607618677221938335883264927641340861244750177828270499754129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F01AtanP2 * (q11EdgeS003G020082F01AtanDown ^ 2)) = q11EdgeS003G020082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F01AtanDown ^ 2) 2 q11EdgeS003G020082F01AtanP2 q11EdgeS003G020082F01AtanP3 q11EdgeS003G020082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0675df8267f83b5e : q11EdgeS003G020082F01AtanP4 = N3.frac (3587937938336441815364498147537297190191541880934025809879962325526250216149857744327361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G020082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F01AtanP4_exact : (q11EdgeS003G020082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G020082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G020082F01AtanP4 = N3.frac (3587937938336441815364498147537297190191541880934025809879962325526250216149857744327361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0675df8267f83b5e
  have hBridge2 : q11EdgeS003G020082F01AtanP3 = N3.frac (463589607618677221938335883264927641340861244750177828270499754129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bf61e8dab27eb867
  have hBridge3 : q11EdgeS003G020082F01AtanDown = N3.frac (87974258553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87974258553 : Int) * (87974258553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7739470167950093653809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F01AtanDown ^ 2) = (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) := pow_two q11EdgeS003G020082F01AtanDown
  have hBridge10 : (q11EdgeS003G020082F01AtanDown ^ 2) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (463589607618677221938335883264927641340861244750177828270499754129 : Int) * (7739470167950093653809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3587937938336441815364498147537297190191541880934025809879962325526250216149857744327361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F01AtanP3 * (q11EdgeS003G020082F01AtanDown ^ 2)) = N3.frac (3587937938336441815364498147537297190191541880934025809879962325526250216149857744327361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3587937938336441815364498147537297190191541880934025809879962325526250216149857744327361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3587937938336441815364498147537297190191541880934025809879962325526250216149857744327361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F01AtanP3 * (q11EdgeS003G020082F01AtanDown ^ 2)) = q11EdgeS003G020082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F01AtanDown ^ 2) 3 q11EdgeS003G020082F01AtanP3 q11EdgeS003G020082F01AtanP4 q11EdgeS003G020082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1eb7f8087bb15efc : q11EdgeS003G020082F01AtanP5 = N3.frac (27768738638211254104418856183287465123435686045753350072998039284875119900823625350120118305942844355500568049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G020082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F01AtanP5_exact : (q11EdgeS003G020082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G020082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G020082F01AtanP5 = N3.frac (27768738638211254104418856183287465123435686045753350072998039284875119900823625350120118305942844355500568049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1eb7f8087bb15efc
  have hBridge2 : q11EdgeS003G020082F01AtanP4 = N3.frac (3587937938336441815364498147537297190191541880934025809879962325526250216149857744327361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0675df8267f83b5e
  have hBridge3 : q11EdgeS003G020082F01AtanDown = N3.frac (87974258553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87974258553 : Int) * (87974258553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7739470167950093653809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F01AtanDown ^ 2) = (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) := pow_two q11EdgeS003G020082F01AtanDown
  have hBridge10 : (q11EdgeS003G020082F01AtanDown ^ 2) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3587937938336441815364498147537297190191541880934025809879962325526250216149857744327361 : Int) * (7739470167950093653809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (27768738638211254104418856183287465123435686045753350072998039284875119900823625350120118305942844355500568049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F01AtanP4 * (q11EdgeS003G020082F01AtanDown ^ 2)) = N3.frac (27768738638211254104418856183287465123435686045753350072998039284875119900823625350120118305942844355500568049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27768738638211254104418856183287465123435686045753350072998039284875119900823625350120118305942844355500568049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (27768738638211254104418856183287465123435686045753350072998039284875119900823625350120118305942844355500568049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F01AtanP4 * (q11EdgeS003G020082F01AtanDown ^ 2)) = q11EdgeS003G020082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F01AtanDown ^ 2) 4 q11EdgeS003G020082F01AtanP4 q11EdgeS003G020082F01AtanP5 q11EdgeS003G020082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c76acb28e7c9d388 : q11EdgeS003G020082F01AtanP6 = N3.frac (214915324292039109739251325658908279391619544634800916080905992813641988808032371222890073412720562794853573079224620607849452548641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G020082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F01AtanP6_exact : (q11EdgeS003G020082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G020082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G020082F01AtanP6 = N3.frac (214915324292039109739251325658908279391619544634800916080905992813641988808032371222890073412720562794853573079224620607849452548641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c76acb28e7c9d388
  have hBridge2 : q11EdgeS003G020082F01AtanP5 = N3.frac (27768738638211254104418856183287465123435686045753350072998039284875119900823625350120118305942844355500568049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1eb7f8087bb15efc
  have hBridge3 : q11EdgeS003G020082F01AtanDown = N3.frac (87974258553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87974258553 : Int) * (87974258553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7739470167950093653809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F01AtanDown ^ 2) = (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanDown) := pow_two q11EdgeS003G020082F01AtanDown
  have hBridge10 : (q11EdgeS003G020082F01AtanDown ^ 2) = N3.frac (7739470167950093653809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27768738638211254104418856183287465123435686045753350072998039284875119900823625350120118305942844355500568049 : Int) * (7739470167950093653809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (214915324292039109739251325658908279391619544634800916080905992813641988808032371222890073412720562794853573079224620607849452548641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F01AtanP5 * (q11EdgeS003G020082F01AtanDown ^ 2)) = N3.frac (214915324292039109739251325658908279391619544634800916080905992813641988808032371222890073412720562794853573079224620607849452548641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (214915324292039109739251325658908279391619544634800916080905992813641988808032371222890073412720562794853573079224620607849452548641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (214915324292039109739251325658908279391619544634800916080905992813641988808032371222890073412720562794853573079224620607849452548641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F01AtanP5 * (q11EdgeS003G020082F01AtanDown ^ 2)) = q11EdgeS003G020082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F01AtanDown ^ 2) 5 q11EdgeS003G020082F01AtanP5 q11EdgeS003G020082F01AtanP6 q11EdgeS003G020082F01AtanP5_exact hBridge19
def q11EdgeS003G020082F01AtanSeries : QI := ⟨((1371618711587354557834281243247590130154124372785847966245991927000187208064765125230103758937829269404894242996511503432854004168483165965905955567425095459303 : Rat) / (5005 * 2 ^ 520)), ((1371618711602993467731168612027201261693372017042165061188538162387047085464734382148103796595055451730971957341166686895929246958161994159595849944453015674393 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G020082F01AtanShifted : QI := ⟨((1371618711587354557834281243247590130154124372785847966245991927000187208064765125230103758937829269404894242996511503432854004168483165965905955567425095459303 : Rat) / (5005 * 2 ^ 520)), ((1371618711602993467731168612027201261693372017042165061188538162387047085464734382148103796595055451730971957341166686895929246958161994159595849944453015674393 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G020082F01AtanPositive : QI := ⟨((488535626555962030789805174957023343337360003301059622601277137222814005282680019297121433115637189503025878861543333013703329034753550358453601834111540679152703670778374923 : Rat) / (95462799072265625 * 2 ^ 520)), ((488535626556260319325548566938186280226969505673893313770512939769885519151679833920974337373211067861452187337961477880307727054276498288405830060808973668669817023153263861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G020082F01AtanValue : QI := ⟨((819660792541 : Rat) / 549755813888), ((409830396271 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_9ef67fe9ecb86493 : q11EdgeS003G020082F01AtanSeries.lo = N3.frac (1371618711587354557834281243247590130154124372785847966245991927000187208064765125230103758937829269404894242996511503432854004168483165965905955567425095459303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1abd7dd2563d0a9 : q11EdgeS003G020082F01AtanSeries.hi = N3.frac (1371618711602993467731168612027201261693372017042165061188538162387047085464734382148103796595055451730971957341166686895929246958161994159595849944453015674393) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F01AtanSeries_exact : atser q11EdgeS003G020082F01AtanRatio = q11EdgeS003G020082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G020082F01AtanRatio q11EdgeS003G020082F01AtanDown q11EdgeS003G020082F01AtanUp q11EdgeS003G020082F01AtanH0 q11EdgeS003G020082F01AtanP6 q11EdgeS003G020082F01AtanSeries
    q11EdgeS003G020082F01AtanDown_exact q11EdgeS003G020082F01AtanUp_exact q11EdgeS003G020082F01AtanH0_exact q11EdgeS003G020082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F01AtanDown = N3.frac (87974258553) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G020082F01AtanUp = N3.frac (43987129277) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G020082F01AtanH0 = N3.frac (992052784444286921481592282980262982539643951264627768030113999276393037882471262466261926256822108104596224385142552950797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e0ef14a619947204
  have hBridge7 : q11EdgeS003G020082F01AtanP6 = N3.frac (214915324292039109739251325658908279391619544634800916080905992813641988808032371222890073412720562794853573079224620607849452548641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c76acb28e7c9d388
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (87974258553 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87974258553 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G020082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (87974258553 : Int) * (992052784444286921481592282980262982539643951264627768030113999276393037882471262466261926256822108104596224385142552950797 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (87275108156925274054138009333035197021877561541116894587984556462406256023921650470799251139937487618520265011726134405055908365416741 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanH0) = N3.frac (87275108156925274054138009333035197021877561541116894587984556462406256023921650470799251139937487618520265011726134405055908365416741) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (87974258553 : Int) * (214915324292039109739251325658908279391619544634800916080905992813641988808032371222890073412720562794853573079224620607849452548641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (18907016306269690319788836536164800058910699361110099752982879278274500268974972109156208110307829870454120535847587126118279759813648142776473 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanP6) = N3.frac (18907016306269690319788836536164800058910699361110099752982879278274500268974972109156208110307829870454120535847587126118279759813648142776473) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (18907016306269690319788836536164800058910699361110099752982879278274500268974972109156208110307829870454120535847587126118279759813648142776473 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (18907016306269690319788836536164800058910699361110099752982879278274500268974972109156208110307829870454120535847587126118279759813648142776473 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanP6) / (13 : Rat)) = N3.frac (18907016306269690319788836536164800058910699361110099752982879278274500268974972109156208110307829870454120535847587126118279759813648142776473) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((87275108156925274054138009333035197021877561541116894587984556462406256023921650470799251139937487618520265011726134405055908365416741 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (18907016306269690319788836536164800058910699361110099752982879278274500268974972109156208110307829870454120535847587126118279759813648142776473 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1371618711587354557834281243247590130154124372785847966245991927000187208064765125230103758937829269404894242996511503432854004168483165965905955567425095459303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanH0) - ((q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanP6) / (13 : Rat))) = N3.frac (1371618711587354557834281243247590130154124372785847966245991927000187208064765125230103758937829269404894242996511503432854004168483165965905955567425095459303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((87275108156925274054138009333035197021877561541116894587984556462406256023921650470799251139937487618520265011726134405055908365416741 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (18907016306269690319788836536164800058910699361110099752982879278274500268974972109156208110307829870454120535847587126118279759813648142776473 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1371618711587369116236837070909136367558257219681893327484499981776997004881809396595310869666353319685139180025511753105666606810570277041321012076495033343513 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanH0) + ((q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanP6) / (13 : Rat))) = N3.frac (1371618711587369116236837070909136367558257219681893327484499981776997004881809396595310869666353319685139180025511753105666606810570277041321012076495033343513) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((43987129277 : Int) * 1099511627776 - (87974258553 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G020082F01AtanUp - q11EdgeS003G020082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1371618711587369116236837070909136367558257219681893327484499981776997004881809396595310869666353319685139180025511753105666606810570277041321012076495033343513 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1371618711602993467731168612027201261693372017042165061188538162387047085464734382148103796595055451730971957341166686895929246958161994159595849944453015674393 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanH0) + ((q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G020082F01AtanUp - q11EdgeS003G020082F01AtanDown)) = N3.frac (1371618711602993467731168612027201261693372017042165061188538162387047085464734382148103796595055451730971957341166686895929246958161994159595849944453015674393) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G020082F01AtanSeries.lo = N3.frac (1371618711587354557834281243247590130154124372785847966245991927000187208064765125230103758937829269404894242996511503432854004168483165965905955567425095459303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ef67fe9ecb86493
  have hBridge52 : q11EdgeS003G020082F01AtanSeries.hi = N3.frac (1371618711602993467731168612027201261693372017042165061188538162387047085464734382148103796595055451730971957341166686895929246958161994159595849944453015674393) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1abd7dd2563d0a9
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1371618711587354557834281243247590130154124372785847966245991927000187208064765125230103758937829269404894242996511503432854004168483165965905955567425095459303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1371618711587354557834281243247590130154124372785847966245991927000187208064765125230103758937829269404894242996511503432854004168483165965905955567425095459303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanH0) - ((q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanP6) / (13 : Rat))) = q11EdgeS003G020082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1371618711602993467731168612027201261693372017042165061188538162387047085464734382148103796595055451730971957341166686895929246958161994159595849944453015674393 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1371618711602993467731168612027201261693372017042165061188538162387047085464734382148103796595055451730971957341166686895929246958161994159595849944453015674393 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanH0) + ((q11EdgeS003G020082F01AtanDown * q11EdgeS003G020082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G020082F01AtanUp - q11EdgeS003G020082F01AtanDown)) = q11EdgeS003G020082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_62a74f15240ed8e4 : q11EdgeS003G020082F01AtanShifted.lo = N3.frac (1371618711587354557834281243247590130154124372785847966245991927000187208064765125230103758937829269404894242996511503432854004168483165965905955567425095459303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f236921060aca4d : q11EdgeS003G020082F01AtanShifted.hi = N3.frac (1371618711602993467731168612027201261693372017042165061188538162387047085464734382148103796595055451730971957341166686895929246958161994159595849944453015674393) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F01AtanShifted_exact : atanS q11EdgeS003G020082F01AtanReduced = q11EdgeS003G020082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G020082F01AtanReduced q11EdgeS003G020082F01AtanRatio q11EdgeS003G020082F01AtanIndex q11EdgeS003G020082F01AtanSeries q11EdgeS003G020082F01AtanShifted
    q11EdgeS003G020082F01AtanIndex_exact q11EdgeS003G020082F01AtanRatio_exact q11EdgeS003G020082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F01AtanSeries.lo = N3.frac (1371618711587354557834281243247590130154124372785847966245991927000187208064765125230103758937829269404894242996511503432854004168483165965905955567425095459303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ef67fe9ecb86493
  have hBridge5 : q11EdgeS003G020082F01AtanSeries.hi = N3.frac (1371618711602993467731168612027201261693372017042165061188538162387047085464734382148103796595055451730971957341166686895929246958161994159595849944453015674393) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1abd7dd2563d0a9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1371618711587354557834281243247590130154124372785847966245991927000187208064765125230103758937829269404894242996511503432854004168483165965905955567425095459303 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1371618711587354557834281243247590130154124372785847966245991927000187208064765125230103758937829269404894242996511503432854004168483165965905955567425095459303 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G020082F01AtanSeries.lo) = N3.frac (1371618711587354557834281243247590130154124372785847966245991927000187208064765125230103758937829269404894242996511503432854004168483165965905955567425095459303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1371618711602993467731168612027201261693372017042165061188538162387047085464734382148103796595055451730971957341166686895929246958161994159595849944453015674393 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1371618711602993467731168612027201261693372017042165061188538162387047085464734382148103796595055451730971957341166686895929246958161994159595849944453015674393 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G020082F01AtanSeries.hi) = N3.frac (1371618711602993467731168612027201261693372017042165061188538162387047085464734382148103796595055451730971957341166686895929246958161994159595849944453015674393) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G020082F01AtanShifted.lo = N3.frac (1371618711587354557834281243247590130154124372785847966245991927000187208064765125230103758937829269404894242996511503432854004168483165965905955567425095459303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62a74f15240ed8e4
  have hBridge17 : q11EdgeS003G020082F01AtanShifted.hi = N3.frac (1371618711602993467731168612027201261693372017042165061188538162387047085464734382148103796595055451730971957341166686895929246958161994159595849944453015674393) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f236921060aca4d
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1371618711587354557834281243247590130154124372785847966245991927000187208064765125230103758937829269404894242996511503432854004168483165965905955567425095459303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1371618711587354557834281243247590130154124372785847966245991927000187208064765125230103758937829269404894242996511503432854004168483165965905955567425095459303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G020082F01AtanSeries.lo) = q11EdgeS003G020082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1371618711602993467731168612027201261693372017042165061188538162387047085464734382148103796595055451730971957341166686895929246958161994159595849944453015674393 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1371618711602993467731168612027201261693372017042165061188538162387047085464734382148103796595055451730971957341166686895929246958161994159595849944453015674393 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G020082F01AtanSeries.hi) = q11EdgeS003G020082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G020082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0ec238ed215905e9 : q11EdgeS003G020082F01AtanPositive.lo = N3.frac (488535626555962030789805174957023343337360003301059622601277137222814005282680019297121433115637189503025878861543333013703329034753550358453601834111540679152703670778374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6aeed8eb8ee22495 : q11EdgeS003G020082F01AtanPositive.hi = N3.frac (488535626556260319325548566938186280226969505673893313770512939769885519151679833920974337373211067861452187337961477880307727054276498288405830060808973668669817023153263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F01AtanPositive_exact : atanP q11EdgeS003G020082F01AtanMagnitude = q11EdgeS003G020082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G020082F01AtanMagnitude q11EdgeS003G020082F01AtanReduced q11EdgeS003G020082F01AtanShifted q11EdgeS003G020082F01AtanPositive
    q11EdgeS003G020082F01AtanReduced_exact q11EdgeS003G020082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F01AtanMagnitude = N3.frac (4914843397068719354269) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (1 : Int) * 393247049725000000000 < (4914843397068719354269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4521596347343719354268 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G020082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G020082F01AtanShifted.lo = N3.frac (1371618711587354557834281243247590130154124372785847966245991927000187208064765125230103758937829269404894242996511503432854004168483165965905955567425095459303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62a74f15240ed8e4
  have hBridge24 : q11EdgeS003G020082F01AtanShifted.hi = N3.frac (1371618711602993467731168612027201261693372017042165061188538162387047085464734382148103796595055451730971957341166686895929246958161994159595849944453015674393) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f236921060aca4d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1371618711602993467731168612027201261693372017042165061188538162387047085464734382148103796595055451730971957341166686895929246958161994159595849944453015674393 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (488535626555962030789805174957023343337360003301059622601277137222814005282680019297121433115637189503025878861543333013703329034753550358453601834111540679152703670778374923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082F01AtanShifted.hi) = N3.frac (488535626555962030789805174957023343337360003301059622601277137222814005282680019297121433115637189503025878861543333013703329034753550358453601834111540679152703670778374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1371618711587354557834281243247590130154124372785847966245991927000187208064765125230103758937829269404894242996511503432854004168483165965905955567425095459303 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (488535626556260319325548566938186280226969505673893313770512939769885519151679833920974337373211067861452187337961477880307727054276498288405830060808973668669817023153263861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082F01AtanShifted.lo) = N3.frac (488535626556260319325548566938186280226969505673893313770512939769885519151679833920974337373211067861452187337961477880307727054276498288405830060808973668669817023153263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G020082F01AtanPositive.lo = N3.frac (488535626555962030789805174957023343337360003301059622601277137222814005282680019297121433115637189503025878861543333013703329034753550358453601834111540679152703670778374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ec238ed215905e9
  have hBridge46 : q11EdgeS003G020082F01AtanPositive.hi = N3.frac (488535626556260319325548566938186280226969505673893313770512939769885519151679833920974337373211067861452187337961477880307727054276498288405830060808973668669817023153263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6aeed8eb8ee22495
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (488535626555962030789805174957023343337360003301059622601277137222814005282680019297121433115637189503025878861543333013703329034753550358453601834111540679152703670778374923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (488535626555962030789805174957023343337360003301059622601277137222814005282680019297121433115637189503025878861543333013703329034753550358453601834111540679152703670778374923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082F01AtanShifted.hi) = q11EdgeS003G020082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (488535626556260319325548566938186280226969505673893313770512939769885519151679833920974337373211067861452187337961477880307727054276498288405830060808973668669817023153263861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (488535626556260319325548566938186280226969505673893313770512939769885519151679833920974337373211067861452187337961477880307727054276498288405830060808973668669817023153263861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082F01AtanShifted.lo) = q11EdgeS003G020082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G020082F01AtanValue_exact : atanI q11EdgeS003G020082F01AtanArgument = q11EdgeS003G020082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G020082F01AtanArgument q11EdgeS003G020082F01AtanMagnitude q11EdgeS003G020082F01AtanPositive q11EdgeS003G020082F01AtanValue
    q11EdgeS003G020082F01AtanMagnitude_exact q11EdgeS003G020082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F01AtanArgument = N3.frac (4914843397068719354269) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (0 : Int) * 393247049725000000000 ≤ (4914843397068719354269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4914843397068719354269 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G020082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082F01AtanPositive.lo = N3.frac (488535626555962030789805174957023343337360003301059622601277137222814005282680019297121433115637189503025878861543333013703329034753550358453601834111540679152703670778374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ec238ed215905e9
  have hBridge10 : q11EdgeS003G020082F01AtanPositive.hi = N3.frac (488535626556260319325548566938186280226969505673893313770512939769885519151679833920974337373211067861452187337961477880307727054276498288405830060808973668669817023153263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6aeed8eb8ee22495
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1639321585082 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (488535626555962030789805174957023343337360003301059622601277137222814005282680019297121433115637189503025878861543333013703329034753550358453601834111540679152703670778374923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 237498189554108044083103079950287762914466899388382449239128745875828498167005679466066198270345659526041338068335926817879920808667363043265437279217678328901416527748661248 rfl
  have hInt13 : (488535626555962030789805174957023343337360003301059622601277137222814005282680019297121433115637189503025878861543333013703329034753550358453601834111540679152703670778374923 : Int) * 1099511627776 < ((1639321585082 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 90168210296295757105217208702154912222418969420528336188148720070594494853102243477749137971477346604762419012832836290142726571575764801372748332478859271098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G020082F01AtanPositive.lo) = N3.frac (1639321585082) 1099511627776 := root129_rdn_cert (1639321585082 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1639321585084 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (488535626556260319325548566938186280226969505673893313770512939769885519151679833920974337373211067861452187337961477880307727054276498288405830060808973668669817023153263861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 237803503185840718338869060273147462729287249800405616320178355913951307261653673552386632479251852044458553289547211996124378876288318652975738612164387007319828135344603135 rfl
  have hInt17 : (488535626556260319325548566938186280226969505673893313770512939769885519151679833920974337373211067861452187337961477880307727054276498288405830060808973668669817023153263861 : Int) * 1099511627776 ≤ (1639321585084 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 89862896664563082849451228379295212407598619008505169107099110032471685758454249391428703762571154086345203791621551111898268503954809191662446999532150592680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G020082F01AtanPositive.hi) = N3.frac (1639321585084) 1099511627776 := root129_rup_cert (1639321585084 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G020082F01AtanValue.lo = N3.frac (819660792541) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G020082F01AtanValue.hi = N3.frac (409830396271) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1639321585082 : Int) * 549755813888 = (819660792541 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G020082F01AtanPositive.lo) = q11EdgeS003G020082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1639321585084 : Int) * 274877906944 = (409830396271 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G020082F01AtanPositive.hi) = q11EdgeS003G020082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G020082F01 : EV := ⟨⟨((62705103075 : Rat) / 34359738368), ((2006563298405 : Rat) / 1099511627776)⟩, ⟨((2976619944133 : Rat) / 2199023255552), ((2976619944135 : Rat) / 2199023255552)⟩, ⟨((819660792541 : Rat) / 549755813888), ((409830396271 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G020082F01AtU_exact : edge q11EdgeS003G020082F01U q11EdgeS003G020082Y = q11EdgeS003G020082F01 := by
  refine q11Edge082_exact q11EdgeS003G020082F01U q11EdgeS003G020082Y q11EdgeS003G020082F01LogArgument q11EdgeS003G020082F01AtanArgument q11EdgeS003G020082F01LogValue q11EdgeS003G020082F01AtanValue q11EdgeS003G020082F01
    q11EdgeS003G020082F01LogArgument_exact q11EdgeS003G020082F01AtanArgument_exact q11EdgeS003G020082F01LogValue_exact q11EdgeS003G020082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F01U = N3.frac (4914843397068719354269) (1273591196524462405000) := rfl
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
  have hInt18 : (0 : Int) * 1273591196524462405000 ≤ (4914843397068719354269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4914843397068719354269 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G020082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254718239304892481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254718239304892480 rfl
  have hInt22 : (0 : Int) * 254718239304892481 ≤ (78649409945000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78649409945000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G020082F01LogValue.lo = N3.frac (2976619944133) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G020082F01LogValue.hi = N3.frac (2976619944135) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2976619944133 : Int) * (2199023255552 : Int) = (2976619944133 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F01LogValue.lo) = N3.frac (2976619944133) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2976619944135 : Int) * (2199023255552 : Int) = (2976619944135 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F01LogValue.hi) = N3.frac (2976619944135) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G020082F01AtanValue.lo = N3.frac (819660792541) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G020082F01AtanValue.hi = N3.frac (409830396271) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2976619944133 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (777596688581 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F01LogValue.lo) - (1 : Rat)) = N3.frac (777596688581) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2800656659223590345449731522560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4914843397068719354269 : Int) * (777596688581 : Int) * (2800656659223590345449731522560000 : Int) = (3821765950454829091977999005902289 : Int) * 1273591196524462405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F01LogValue.lo) - (1 : Rat))) = N3.frac (3821765950454829091977999005902289) (2800656659223590345449731522560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2188013015018429957382602752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (78649409945000000 : Int) * (819660792541 : Int) * (2188013015018429957382602752 : Int) = (1007278713881261050316328125 : Int) * 254718239304892481 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G020082Y * q11EdgeS003G020082F01AtanValue.lo) = N3.frac (1007278713881261050316328125) (2188013015018429957382602752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2800656659223590345449731522560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2188013015018429957382602752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2800656659223590345449731522560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3821765950454829091977999005902289 : Int) * 2188013015018429957382602752 + (1007278713881261050316328125 : Int) * 2800656659223590345449731522560000) * (2800656659223590345449731522560000 : Int) = (5111082704222843236382899005902289 : Int) * 2800656659223590345449731522560000 * 2188013015018429957382602752 := rfl
  have hBridge57 : ((q11EdgeS003G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F01AtanValue.lo)) = N3.frac (5111082704222843236382899005902289) (2800656659223590345449731522560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2976619944135 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (777596688583 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F01LogValue.hi) - (1 : Rat)) = N3.frac (777596688583) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2800656659223590345449731522560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4914843397068719354269 : Int) * (777596688583 : Int) * (2800656659223590345449731522560000 : Int) = (3821765950464658778772136444610827 : Int) * 1273591196524462405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F01LogValue.hi) - (1 : Rat))) = N3.frac (3821765950464658778772136444610827) (2800656659223590345449731522560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1094006507509214978691301376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (78649409945000000 : Int) * (409830396271 : Int) * (1094006507509214978691301376 : Int) = (503639356941244973673359375 : Int) * 254718239304892481 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G020082Y * q11EdgeS003G020082F01AtanValue.hi) = N3.frac (503639356941244973673359375) (1094006507509214978691301376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2800656659223590345449731522560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1094006507509214978691301376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2800656659223590345449731522560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3821765950464658778772136444610827 : Int) * 1094006507509214978691301376 + (503639356941244973673359375 : Int) * 2800656659223590345449731522560000) * (2800656659223590345449731522560000 : Int) = (5111082704234245911375936444610827 : Int) * 2800656659223590345449731522560000 * 1094006507509214978691301376 := rfl
  have hBridge77 : ((q11EdgeS003G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F01AtanValue.hi)) = N3.frac (5111082704234245911375936444610827) (2800656659223590345449731522560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2800656659223590345449731522560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2006563298400 : Int) * 2800656659223590345449731522560000 ≤ (5111082704222843236382899005902289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206089222224517086990398090379264 rfl
  have hInt80 : (5111082704222843236382899005902289 : Int) * 1099511627776 < ((2006563298400 : Int)+1) * 2800656659223590345449731522560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2594567436999073258459333432180735 rfl
  have hBridge81 : (rdn ((q11EdgeS003G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F01AtanValue.lo))) = N3.frac (2006563298400) 1099511627776 := root129_rdn_cert (2006563298400 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2800656659223590345449731522560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2006563298405 : Int)-1) * 2800656659223590345449731522560000 < (5111082704234245911375936444610827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1540836327925439406125919609290751 rfl
  have hInt84 : (5111082704234245911375936444610827 : Int) * 1099511627776 ≤ (2006563298405 : Int) * 2800656659223590345449731522560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1259820331298150939323811913269248 rfl
  have hBridge85 : (rup ((q11EdgeS003G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F01AtanValue.hi))) = N3.frac (2006563298405) 1099511627776 := root129_rup_cert (2006563298405 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G020082F01.g.lo = N3.frac (62705103075) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2006563298400 : Int) * 34359738368 = (62705103075 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F01AtanValue.lo))) = q11EdgeS003G020082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G020082F01.g.hi = N3.frac (2006563298405) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2006563298405 : Int) * 1099511627776 = (2006563298405 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F01AtanValue.hi))) = q11EdgeS003G020082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G020082F01.l.lo = N3.frac (2976619944133) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2976619944133 : Int) * 2199023255552 = (2976619944133 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F01LogValue.lo) = q11EdgeS003G020082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G020082F01.l.hi = N3.frac (2976619944135) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2976619944135 : Int) * 2199023255552 = (2976619944135 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F01LogValue.hi) = q11EdgeS003G020082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G020082F01.a.lo = N3.frac (819660792541) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (819660792541 : Int) * 549755813888 = (819660792541 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G020082F01AtanValue.lo = q11EdgeS003G020082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G020082F01.a.hi = N3.frac (409830396271) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (409830396271 : Int) * 274877906944 = (409830396271 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G020082F01AtanValue.hi = q11EdgeS003G020082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G020082F01_exact : edge (q11EdgeS003G020082X + frequencyEdge 1) q11EdgeS003G020082Y = q11EdgeS003G020082F01 := by
  rw [q11EdgeS003G020082F01U_exact]
  exact q11EdgeS003G020082F01AtU_exact

end Li2Lean.P0.Q11Data
end
