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
def q11EdgeS003G020082F02U : Rat := ((6188434593593181759269 : Rat) / 1273591196524462405000)
def q11EdgeS003G020082F02LogArgument : Rat := ((38451365961298225309921245584563465867414361 : Rat) / 1622034535864611819557033574258384025000000)
def q11EdgeS003G020082F02AtanArgument : Rat := ((6188434593593181759269 : Rat) / 393247049725000000000)
theorem q11EdgeS003G020082F02U_exact : q11EdgeS003G020082X + frequencyEdge 2 = q11EdgeS003G020082F02U := by
  have hBridge1 : q11EdgeS003G020082X = N3.frac (3004456602282025746769) (1273591196524462405000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004456602282025746769 : Int) * 2 + (5 : Int) * 1273591196524462405000) * (1273591196524462405000 : Int) = (6188434593593181759269 : Int) * 1273591196524462405000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G020082X + frequencyEdge 2) = N3.frac (6188434593593181759269) (1273591196524462405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G020082F02U = N3.frac (6188434593593181759269) (1273591196524462405000) := rfl
  have hInt9 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6188434593593181759269 : Int) * 1273591196524462405000 = (6188434593593181759269 : Int) * 1273591196524462405000 := rfl
  have hBridge12 : (q11EdgeS003G020082X + frequencyEdge 2) = q11EdgeS003G020082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G020082F02LogArgument_exact : q11EdgeS003G020082F02U ^ 2 + q11EdgeS003G020082Y ^ 2 = q11EdgeS003G020082F02LogArgument := by
  have hBridge1 : q11EdgeS003G020082F02U = N3.frac (6188434593593181759269) (1273591196524462405000) := rfl
  have hInt2 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6188434593593181759269 : Int) * (6188434593593181759269 : Int) * (1622034535864611819557033574258384025000000 : Int) = (38296722719180808687345620584563465867414361 : Int) * 1273591196524462405000 * 1273591196524462405000 := rfl
  have hBridge6 : (q11EdgeS003G020082F02U * q11EdgeS003G020082F02U) = N3.frac (38296722719180808687345620584563465867414361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F02U ^ 2) = (q11EdgeS003G020082F02U * q11EdgeS003G020082F02U) := pow_two q11EdgeS003G020082F02U
  have hBridge8 : (q11EdgeS003G020082F02U ^ 2) = N3.frac (38296722719180808687345620584563465867414361) (1622034535864611819557033574258384025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((38296722719180808687345620584563465867414361 : Int) * 64881381434584472782281342970335361 + (6185729684696664903025000000000000 : Int) * 1622034535864611819557033574258384025000000) * (1622034535864611819557033574258384025000000 : Int) = (38451365961298225309921245584563465867414361 : Int) * 1622034535864611819557033574258384025000000 * 64881381434584472782281342970335361 := rfl
  have hBridge21 : ((q11EdgeS003G020082F02U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = N3.frac (38451365961298225309921245584563465867414361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G020082F02LogArgument = N3.frac (38451365961298225309921245584563465867414361) (1622034535864611819557033574258384025000000) := rfl
  have hInt23 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38451365961298225309921245584563465867414361 : Int) * 1622034535864611819557033574258384025000000 = (38451365961298225309921245584563465867414361 : Int) * 1622034535864611819557033574258384025000000 := rfl
  have hBridge26 : ((q11EdgeS003G020082F02U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = q11EdgeS003G020082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G020082F02AtanArgument_exact : q11EdgeS003G020082F02U / q11EdgeS003G020082Y = q11EdgeS003G020082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G020082F02U = N3.frac (6188434593593181759269) (1273591196524462405000) := rfl
  have hBridge2 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78649409945000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6188434593593181759269 : Int) * 254718239304892481 * (393247049725000000000 : Int) = (6188434593593181759269 : Int) * 1273591196524462405000 * (78649409945000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G020082F02U / q11EdgeS003G020082Y) = N3.frac (6188434593593181759269) (393247049725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G020082F02AtanArgument = N3.frac (6188434593593181759269) (393247049725000000000) := rfl
  have hInt10 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6188434593593181759269 : Int) * 393247049725000000000 = (6188434593593181759269 : Int) * 393247049725000000000 := rfl
  have hBridge13 : (q11EdgeS003G020082F02U / q11EdgeS003G020082Y) = q11EdgeS003G020082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G020082F02LogK : Int := 5
def q11EdgeS003G020082F02LogDown : Rat := ((407259785507 : Rat) / 549755813888)
def q11EdgeS003G020082F02LogUp : Rat := ((814519571015 : Rat) / 1099511627776)
def q11EdgeS003G020082F02LogY : Rat := ((-142496028381 : Rat) / 957015599395)
theorem q11EdgeS003G020082F02LogK_exact : logRed q11EdgeS003G020082F02LogArgument = q11EdgeS003G020082F02LogK := by
  have hBridge1 : q11EdgeS003G020082F02LogArgument = N3.frac (38451365961298225309921245584563465867414361) (1622034535864611819557033574258384025000000) := rfl
  have hInt2 : (1622034535864611819557033574258384025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (282236774237963623212139994950512467499241 : Int) * 38451365961298225309921245584563465867414361 + (-6690603223300342183017660558834662333289136 : Int) * 1622034535864611819557033574258384025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G020082F02LogArgument.num = (38451365961298225309921245584563465867414361 : Int) ∧ q11EdgeS003G020082F02LogArgument.den = (1622034535864611819557033574258384025000000 : Nat) := N3.canonical hInt2 (282236774237963623212139994950512467499241) (-6690603223300342183017660558834662333289136) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 38451365961298225309921245584563465867414361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (38451365961298225309921245584563465867414361 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 38451365961298225309921245584563465867414361 = 144 := N3.log2 hInt5 hInt6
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
  have hInt21 : (38451365961298225309921245584563465867414361 : Int) * 1 * (25952552573833789112912537188134144400000000 : Int) = (38451365961298225309921245584563465867414361 : Int) * 1622034535864611819557033574258384025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G020082F02LogArgument / pow2z (4 : Int)) = N3.frac (38451365961298225309921245584563465867414361) (25952552573833789112912537188134144400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25952552573833789112912537188134144400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25952552573833789112912537188134144399999999 rfl
  have hInt41 : (4 : Int) * 25952552573833789112912537188134144400000000 < (38451365961298225309921245584563465867414361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11543887588559519478113588001153820002243082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G020082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G020082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G020082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 38451365961298225309921245584563465867414361 : Int) - (Nat.log2 1622034535864611819557033574258384025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G020082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G020082F02LogDown_exact : rdn (q11EdgeS003G020082F02LogArgument / pow2z q11EdgeS003G020082F02LogK) = q11EdgeS003G020082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G020082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G020082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F02LogArgument = N3.frac (38451365961298225309921245584563465867414361) (1622034535864611819557033574258384025000000) := rfl
  have hInt10 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51905105147667578225825074376268288800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38451365961298225309921245584563465867414361 : Int) * 1 * (51905105147667578225825074376268288800000000 : Int) = (38451365961298225309921245584563465867414361 : Int) * 1622034535864611819557033574258384025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F02LogArgument / pow2z q11EdgeS003G020082F02LogK) = N3.frac (38451365961298225309921245584563465867414361) (51905105147667578225825074376268288800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51905105147667578225825074376268288800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (814519571014 : Int) * 51905105147667578225825074376268288800000000 ≤ (38451365961298225309921245584563465867414361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2931789516184017886138798713119016188891136 rfl
  have hInt18 : (38451365961298225309921245584563465867414361 : Int) * 1099511627776 < ((814519571014 : Int)+1) * 51905105147667578225825074376268288800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48973315631483560339686275663149272611108863 rfl
  have hBridge19 : (rdn (q11EdgeS003G020082F02LogArgument / pow2z q11EdgeS003G020082F02LogK)) = N3.frac (814519571014) 1099511627776 := root129_rdn_cert (814519571014 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082F02LogDown = N3.frac (407259785507) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (814519571014 : Int) * 549755813888 = (407259785507 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G020082F02LogArgument / pow2z q11EdgeS003G020082F02LogK)) = q11EdgeS003G020082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082F02LogUp_exact : rup (q11EdgeS003G020082F02LogArgument / pow2z q11EdgeS003G020082F02LogK) = q11EdgeS003G020082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G020082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G020082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F02LogArgument = N3.frac (38451365961298225309921245584563465867414361) (1622034535864611819557033574258384025000000) := rfl
  have hInt10 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51905105147667578225825074376268288800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38451365961298225309921245584563465867414361 : Int) * 1 * (51905105147667578225825074376268288800000000 : Int) = (38451365961298225309921245584563465867414361 : Int) * 1622034535864611819557033574258384025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F02LogArgument / pow2z q11EdgeS003G020082F02LogK) = N3.frac (38451365961298225309921245584563465867414361) (51905105147667578225825074376268288800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51905105147667578225825074376268288800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((814519571015 : Int)-1) * 51905105147667578225825074376268288800000000 < (38451365961298225309921245584563465867414361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2931789516184017886138798713119016188891135 rfl
  have hInt18 : (38451365961298225309921245584563465867414361 : Int) * 1099511627776 ≤ (814519571015 : Int) * 51905105147667578225825074376268288800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48973315631483560339686275663149272611108864 rfl
  have hBridge19 : (rup (q11EdgeS003G020082F02LogArgument / pow2z q11EdgeS003G020082F02LogK)) = N3.frac (814519571015) 1099511627776 := root129_rup_cert (814519571015 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082F02LogUp = N3.frac (814519571015) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (814519571015 : Int) * 1099511627776 = (814519571015 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G020082F02LogArgument / pow2z q11EdgeS003G020082F02LogK)) = q11EdgeS003G020082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082F02LogY_exact : logCoordinate q11EdgeS003G020082F02LogDown = q11EdgeS003G020082F02LogY := by
  have hBridge1 : q11EdgeS003G020082F02LogDown = N3.frac (407259785507) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((407259785507 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-142496028381 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G020082F02LogDown - (1 : Rat)) = N3.frac (-142496028381) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((407259785507 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (957015599395 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G020082F02LogDown + (1 : Rat)) = N3.frac (957015599395) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-142496028381 : Int) * 549755813888 * (957015599395 : Int) = (-142496028381 : Int) * 549755813888 * (957015599395 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G020082F02LogDown - (1 : Rat)) / (q11EdgeS003G020082F02LogDown + (1 : Rat))) = N3.frac (-142496028381) (957015599395) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G020082F02LogDown = ((q11EdgeS003G020082F02LogDown - (1 : Rat)) / (q11EdgeS003G020082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G020082F02LogDown = N3.frac (-142496028381) (957015599395) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G020082F02LogY = N3.frac (-142496028381) (957015599395) := rfl
  have hInt23 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-142496028381 : Int) * 957015599395 = (-142496028381 : Int) * 957015599395 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G020082F02LogDown = q11EdgeS003G020082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G020082F02LogH0 : Rat := ((7142061114829854849602368135429423284729614776726485348127449110567704134597556134717306756632738537055536155356700394276 : Rat) / 7088965351801263148462190909610732716402302812519819160258299060079287125960268816472961461060983982113748836925888671875)
def q11EdgeS003G020082F02LogH1 : Rat := ((7844686658167332538779025001134515273447799727861053362778565924002880591605885433144048741320523 : Rat) / 23220206342347492125795699693388433782041261799646520010921651955584677729124907275605859887890625)
def q11EdgeS003G020082F02LogH2 : Rat := ((1717430335333001199441026288840527476944815171933516602761815935666324256 : Rat) / 8450974402917828713817017311970375192680852379324727146866132409748921875)
def q11EdgeS003G020082F02LogH3 : Rat := ((9389168891616694738413827918492243120420635388647 : Rat) / 64590224282330573784334668185909576674279421148125)
def q11EdgeS003G020082F02LogH4 : Rat := ((10257413495278311185356724 : Rat) / 90672006891051741312236475)
def q11EdgeS003G020082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082F02LogP1 : Rat := ((20305118104358757481161 : Rat) / 915878857485371124366025)
def q11EdgeS003G020082F02LogP2 : Rat := ((412297821231957780867464027007776985269907921 : Rat) / 838834081588708750445904781635189307458174300625)
def q11EdgeS003G020082F02LogP3 : Rat := ((8371755954284696447488954078745064004305636400103560149468362176281 : Rat) / 768270400265257155801547028360943199334622943574975195169648400886265625)
def q11EdgeS003G020082F02LogP4 : Rat := ((169989493392619416285106228367341662783126088027030605239519255639604098778846655818542241 : Rat) / 703642616434772488660475748284497993395189751504440000330959150169232658458330523503207875390625)
def q11EdgeS003G020082F02LogP5 : Rat := ((3451656739837249892065993497399214373659496896085924556165084753962316542754785533774089458847959583060040221801 : Rat) / 644451395618296649860199173600975701491118437501801741841663550916298829632751710588451041914634907464886257902353515625)
def q11EdgeS003G020082F02LogP6 : Rat := ((70086297758101268474777651383145979639482418309400460817292111303970282046094489871664835939144820341715289971542612379908674518990961 : Rat) / 590239407923738442451395070899272546586114856437505877924211777541224125050152460541416821766802039122456043225286831035610841297966758056640625)
theorem q11EdgeS003G020082F02LogH6_exact : hsum (q11EdgeS003G020082F02LogY ^ 2) 6 0 = q11EdgeS003G020082F02LogH6 := by
  have hBridge1 : q11EdgeS003G020082F02LogY = N3.frac (-142496028381) (957015599395) := rfl
  have hInt2 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142496028381 : Int) * (-142496028381 : Int) * (915878857485371124366025 : Int) = (20305118104358757481161 : Int) * 957015599395 * 957015599395 := rfl
  have hBridge6 : (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) = N3.frac (20305118104358757481161) (915878857485371124366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F02LogY ^ 2) = (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) := pow_two q11EdgeS003G020082F02LogY
  have hBridge8 : (q11EdgeS003G020082F02LogY ^ 2) = N3.frac (20305118104358757481161) (915878857485371124366025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G020082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G020082F02LogH5_exact : hsum (q11EdgeS003G020082F02LogY ^ 2) 5 1 = q11EdgeS003G020082F02LogH5 := by
  have hBridge1 : q11EdgeS003G020082F02LogY = N3.frac (-142496028381) (957015599395) := rfl
  have hInt2 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142496028381 : Int) * (-142496028381 : Int) * (915878857485371124366025 : Int) = (20305118104358757481161 : Int) * 957015599395 * 957015599395 := rfl
  have hBridge6 : (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) = N3.frac (20305118104358757481161) (915878857485371124366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F02LogY ^ 2) = (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) := pow_two q11EdgeS003G020082F02LogY
  have hBridge8 : (q11EdgeS003G020082F02LogY ^ 2) = N3.frac (20305118104358757481161) (915878857485371124366025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20305118104358757481161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 915878857485371124366025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G020082F02LogY ^ 2) * q11EdgeS003G020082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082F02LogY ^ 2) * q11EdgeS003G020082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082F02LogY ^ 2) * q11EdgeS003G020082F02LogH6)) = q11EdgeS003G020082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F02LogY ^ 2) 5 0 q11EdgeS003G020082F02LogH6 q11EdgeS003G020082F02LogH5 q11EdgeS003G020082F02LogH6_exact hBridge32
theorem q11EdgeS003G020082F02LogH4_exact : hsum (q11EdgeS003G020082F02LogY ^ 2) 4 2 = q11EdgeS003G020082F02LogH4 := by
  have hBridge1 : q11EdgeS003G020082F02LogY = N3.frac (-142496028381) (957015599395) := rfl
  have hInt2 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142496028381 : Int) * (-142496028381 : Int) * (915878857485371124366025 : Int) = (20305118104358757481161 : Int) * 957015599395 * 957015599395 := rfl
  have hBridge6 : (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) = N3.frac (20305118104358757481161) (915878857485371124366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F02LogY ^ 2) = (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) := pow_two q11EdgeS003G020082F02LogY
  have hBridge8 : (q11EdgeS003G020082F02LogY ^ 2) = N3.frac (20305118104358757481161) (915878857485371124366025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F02LogH4 = N3.frac (10257413495278311185356724) (90672006891051741312236475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10074667432339082368026275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20305118104358757481161 : Int) * (1 : Int) * (10074667432339082368026275 : Int) = (20305118104358757481161 : Int) * 915878857485371124366025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G020082F02LogY ^ 2) * q11EdgeS003G020082F02LogH5) = N3.frac (20305118104358757481161) (10074667432339082368026275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10074667432339082368026275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90672006891051741312236475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10074667432339082368026275 + (20305118104358757481161 : Int) * 9) * (90672006891051741312236475 : Int) = (10257413495278311185356724 : Int) * 9 * 10074667432339082368026275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082F02LogY ^ 2) * q11EdgeS003G020082F02LogH5)) = N3.frac (10257413495278311185356724) (90672006891051741312236475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90672006891051741312236475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90672006891051741312236475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10257413495278311185356724 : Int) * 90672006891051741312236475 = (10257413495278311185356724 : Int) * 90672006891051741312236475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082F02LogY ^ 2) * q11EdgeS003G020082F02LogH5)) = q11EdgeS003G020082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F02LogY ^ 2) 4 1 q11EdgeS003G020082F02LogH5 q11EdgeS003G020082F02LogH4 q11EdgeS003G020082F02LogH5_exact hBridge32
theorem q11EdgeS003G020082F02LogH3_exact : hsum (q11EdgeS003G020082F02LogY ^ 2) 3 3 = q11EdgeS003G020082F02LogH3 := by
  have hBridge1 : q11EdgeS003G020082F02LogY = N3.frac (-142496028381) (957015599395) := rfl
  have hInt2 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142496028381 : Int) * (-142496028381 : Int) * (915878857485371124366025 : Int) = (20305118104358757481161 : Int) * 957015599395 * 957015599395 := rfl
  have hBridge6 : (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) = N3.frac (20305118104358757481161) (915878857485371124366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F02LogY ^ 2) = (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) := pow_two q11EdgeS003G020082F02LogY
  have hBridge8 : (q11EdgeS003G020082F02LogY ^ 2) = N3.frac (20305118104358757481161) (915878857485371124366025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F02LogH3 = N3.frac (9389168891616694738413827918492243120420635388647) (64590224282330573784334668185909576674279421148125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F02LogH4 = N3.frac (10257413495278311185356724) (90672006891051741312236475) := rfl
  have hInt19 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90672006891051741312236475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9227174897475796254904952597987082382039917306875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20305118104358757481161 : Int) * (10257413495278311185356724 : Int) * (9227174897475796254904952597987082382039917306875 : Int) = (23141999162985497644125045786451534054388297396 : Int) * 915878857485371124366025 * 90672006891051741312236475 := rfl
  have hBridge23 : ((q11EdgeS003G020082F02LogY ^ 2) * q11EdgeS003G020082F02LogH4) = N3.frac (23141999162985497644125045786451534054388297396) (9227174897475796254904952597987082382039917306875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9227174897475796254904952597987082382039917306875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64590224282330573784334668185909576674279421148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9227174897475796254904952597987082382039917306875 + (23141999162985497644125045786451534054388297396 : Int) * 7) * (64590224282330573784334668185909576674279421148125 : Int) = (9389168891616694738413827918492243120420635388647 : Int) * 7 * 9227174897475796254904952597987082382039917306875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082F02LogY ^ 2) * q11EdgeS003G020082F02LogH4)) = N3.frac (9389168891616694738413827918492243120420635388647) (64590224282330573784334668185909576674279421148125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64590224282330573784334668185909576674279421148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64590224282330573784334668185909576674279421148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9389168891616694738413827918492243120420635388647 : Int) * 64590224282330573784334668185909576674279421148125 = (9389168891616694738413827918492243120420635388647 : Int) * 64590224282330573784334668185909576674279421148125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082F02LogY ^ 2) * q11EdgeS003G020082F02LogH4)) = q11EdgeS003G020082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F02LogY ^ 2) 3 2 q11EdgeS003G020082F02LogH4 q11EdgeS003G020082F02LogH3 q11EdgeS003G020082F02LogH4_exact hBridge32
theorem q11EdgeS003G020082F02LogH2_exact : hsum (q11EdgeS003G020082F02LogY ^ 2) 2 4 = q11EdgeS003G020082F02LogH2 := by
  have hBridge1 : q11EdgeS003G020082F02LogY = N3.frac (-142496028381) (957015599395) := rfl
  have hInt2 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142496028381 : Int) * (-142496028381 : Int) * (915878857485371124366025 : Int) = (20305118104358757481161 : Int) * 957015599395 * 957015599395 := rfl
  have hBridge6 : (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) = N3.frac (20305118104358757481161) (915878857485371124366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F02LogY ^ 2) = (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) := pow_two q11EdgeS003G020082F02LogY
  have hBridge8 : (q11EdgeS003G020082F02LogY ^ 2) = N3.frac (20305118104358757481161) (915878857485371124366025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F02LogH2 = N3.frac (1717430335333001199441026288840527476944815171933516602761815935666324256) (8450974402917828713817017311970375192680852379324727146866132409748921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F02LogH3 = N3.frac (9389168891616694738413827918492243120420635388647) (64590224282330573784334668185909576674279421148125) := rfl
  have hInt19 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64590224282330573784334668185909576674279421148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8450974402917828713817017311970375192680852379324727146866132409748921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20305118104358757481161 : Int) * (9389168891616694738413827918492243120420635388647 : Int) * (8450974402917828713817017311970375192680852379324727146866132409748921875 : Int) = (27235454749435456677622826446452438408644696068571173388589453716539881 : Int) * 915878857485371124366025 * 64590224282330573784334668185909576674279421148125 := rfl
  have hBridge23 : ((q11EdgeS003G020082F02LogY ^ 2) * q11EdgeS003G020082F02LogH3) = N3.frac (27235454749435456677622826446452438408644696068571173388589453716539881) (8450974402917828713817017311970375192680852379324727146866132409748921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8450974402917828713817017311970375192680852379324727146866132409748921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8450974402917828713817017311970375192680852379324727146866132409748921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8450974402917828713817017311970375192680852379324727146866132409748921875 + (27235454749435456677622826446452438408644696068571173388589453716539881 : Int) * 5) * (8450974402917828713817017311970375192680852379324727146866132409748921875 : Int) = (1717430335333001199441026288840527476944815171933516602761815935666324256 : Int) * 5 * 8450974402917828713817017311970375192680852379324727146866132409748921875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082F02LogY ^ 2) * q11EdgeS003G020082F02LogH3)) = N3.frac (1717430335333001199441026288840527476944815171933516602761815935666324256) (8450974402917828713817017311970375192680852379324727146866132409748921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8450974402917828713817017311970375192680852379324727146866132409748921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8450974402917828713817017311970375192680852379324727146866132409748921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1717430335333001199441026288840527476944815171933516602761815935666324256 : Int) * 8450974402917828713817017311970375192680852379324727146866132409748921875 = (1717430335333001199441026288840527476944815171933516602761815935666324256 : Int) * 8450974402917828713817017311970375192680852379324727146866132409748921875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082F02LogY ^ 2) * q11EdgeS003G020082F02LogH3)) = q11EdgeS003G020082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F02LogY ^ 2) 2 3 q11EdgeS003G020082F02LogH3 q11EdgeS003G020082F02LogH2 q11EdgeS003G020082F02LogH3_exact hBridge32
theorem q11EdgeS003G020082F02LogH1_exact : hsum (q11EdgeS003G020082F02LogY ^ 2) 1 5 = q11EdgeS003G020082F02LogH1 := by
  have hBridge1 : q11EdgeS003G020082F02LogY = N3.frac (-142496028381) (957015599395) := rfl
  have hInt2 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142496028381 : Int) * (-142496028381 : Int) * (915878857485371124366025 : Int) = (20305118104358757481161 : Int) * 957015599395 * 957015599395 := rfl
  have hBridge6 : (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) = N3.frac (20305118104358757481161) (915878857485371124366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F02LogY ^ 2) = (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) := pow_two q11EdgeS003G020082F02LogY
  have hBridge8 : (q11EdgeS003G020082F02LogY ^ 2) = N3.frac (20305118104358757481161) (915878857485371124366025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F02LogH1 = N3.frac (7844686658167332538779025001134515273447799727861053362778565924002880591605885433144048741320523) (23220206342347492125795699693388433782041261799646520010921651955584677729124907275605859887890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F02LogH2 = N3.frac (1717430335333001199441026288840527476944815171933516602761815935666324256) (8450974402917828713817017311970375192680852379324727146866132409748921875) := rfl
  have hInt19 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8450974402917828713817017311970375192680852379324727146866132409748921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7740068780782497375265233231129477927347087266548840003640550651861559243041635758535286629296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20305118104358757481161 : Int) * (1717430335333001199441026288840527476944815171933516602761815935666324256 : Int) * (7740068780782497375265233231129477927347087266548840003640550651861559243041635758535286629296875 : Int) = (34872625794945054504597256668345782033570820437404453046005090713773782854749891536254037341216 : Int) * 915878857485371124366025 * 8450974402917828713817017311970375192680852379324727146866132409748921875 := rfl
  have hBridge23 : ((q11EdgeS003G020082F02LogY ^ 2) * q11EdgeS003G020082F02LogH2) = N3.frac (34872625794945054504597256668345782033570820437404453046005090713773782854749891536254037341216) (7740068780782497375265233231129477927347087266548840003640550651861559243041635758535286629296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7740068780782497375265233231129477927347087266548840003640550651861559243041635758535286629296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23220206342347492125795699693388433782041261799646520010921651955584677729124907275605859887890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7740068780782497375265233231129477927347087266548840003640550651861559243041635758535286629296875 + (34872625794945054504597256668345782033570820437404453046005090713773782854749891536254037341216 : Int) * 3) * (23220206342347492125795699693388433782041261799646520010921651955584677729124907275605859887890625 : Int) = (7844686658167332538779025001134515273447799727861053362778565924002880591605885433144048741320523 : Int) * 3 * 7740068780782497375265233231129477927347087266548840003640550651861559243041635758535286629296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082F02LogY ^ 2) * q11EdgeS003G020082F02LogH2)) = N3.frac (7844686658167332538779025001134515273447799727861053362778565924002880591605885433144048741320523) (23220206342347492125795699693388433782041261799646520010921651955584677729124907275605859887890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23220206342347492125795699693388433782041261799646520010921651955584677729124907275605859887890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23220206342347492125795699693388433782041261799646520010921651955584677729124907275605859887890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7844686658167332538779025001134515273447799727861053362778565924002880591605885433144048741320523 : Int) * 23220206342347492125795699693388433782041261799646520010921651955584677729124907275605859887890625 = (7844686658167332538779025001134515273447799727861053362778565924002880591605885433144048741320523 : Int) * 23220206342347492125795699693388433782041261799646520010921651955584677729124907275605859887890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082F02LogY ^ 2) * q11EdgeS003G020082F02LogH2)) = q11EdgeS003G020082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F02LogY ^ 2) 1 4 q11EdgeS003G020082F02LogH2 q11EdgeS003G020082F02LogH1 q11EdgeS003G020082F02LogH2_exact hBridge32
theorem q11EdgeS003G020082F02LogH0_exact : hsum (q11EdgeS003G020082F02LogY ^ 2) 0 6 = q11EdgeS003G020082F02LogH0 := by
  have hBridge1 : q11EdgeS003G020082F02LogY = N3.frac (-142496028381) (957015599395) := rfl
  have hInt2 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142496028381 : Int) * (-142496028381 : Int) * (915878857485371124366025 : Int) = (20305118104358757481161 : Int) * 957015599395 * 957015599395 := rfl
  have hBridge6 : (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) = N3.frac (20305118104358757481161) (915878857485371124366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F02LogY ^ 2) = (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) := pow_two q11EdgeS003G020082F02LogY
  have hBridge8 : (q11EdgeS003G020082F02LogY ^ 2) = N3.frac (20305118104358757481161) (915878857485371124366025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F02LogH0 = N3.frac (7142061114829854849602368135429423284729614776726485348127449110567704134597556134717306756632738537055536155356700394276) (7088965351801263148462190909610732716402302812519819160258299060079287125960268816472961461060983982113748836925888671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F02LogH1 = N3.frac (7844686658167332538779025001134515273447799727861053362778565924002880591605885433144048741320523) (23220206342347492125795699693388433782041261799646520010921651955584677729124907275605859887890625) := rfl
  have hInt19 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23220206342347492125795699693388433782041261799646520010921651955584677729124907275605859887890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7088965351801263148462190909610732716402302812519819160258299060079287125960268816472961461060983982113748836925888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20305118104358757481161 : Int) * (7844686658167332538779025001134515273447799727861053362778565924002880591605885433144048741320523 : Int) * (7088965351801263148462190909610732716402302812519819160258299060079287125960268816472961461060983982113748836925888671875 : Int) = (53095763028591701140177225818690568327311964206666187869150050488417008637287318244345295571754554941787318430811722401 : Int) * 915878857485371124366025 * 23220206342347492125795699693388433782041261799646520010921651955584677729124907275605859887890625 := rfl
  have hBridge23 : ((q11EdgeS003G020082F02LogY ^ 2) * q11EdgeS003G020082F02LogH1) = N3.frac (53095763028591701140177225818690568327311964206666187869150050488417008637287318244345295571754554941787318430811722401) (7088965351801263148462190909610732716402302812519819160258299060079287125960268816472961461060983982113748836925888671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7088965351801263148462190909610732716402302812519819160258299060079287125960268816472961461060983982113748836925888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7088965351801263148462190909610732716402302812519819160258299060079287125960268816472961461060983982113748836925888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7088965351801263148462190909610732716402302812519819160258299060079287125960268816472961461060983982113748836925888671875 + (53095763028591701140177225818690568327311964206666187869150050488417008637287318244345295571754554941787318430811722401 : Int) * 1) * (7088965351801263148462190909610732716402302812519819160258299060079287125960268816472961461060983982113748836925888671875 : Int) = (7142061114829854849602368135429423284729614776726485348127449110567704134597556134717306756632738537055536155356700394276 : Int) * 1 * 7088965351801263148462190909610732716402302812519819160258299060079287125960268816472961461060983982113748836925888671875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082F02LogY ^ 2) * q11EdgeS003G020082F02LogH1)) = N3.frac (7142061114829854849602368135429423284729614776726485348127449110567704134597556134717306756632738537055536155356700394276) (7088965351801263148462190909610732716402302812519819160258299060079287125960268816472961461060983982113748836925888671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7088965351801263148462190909610732716402302812519819160258299060079287125960268816472961461060983982113748836925888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7088965351801263148462190909610732716402302812519819160258299060079287125960268816472961461060983982113748836925888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7142061114829854849602368135429423284729614776726485348127449110567704134597556134717306756632738537055536155356700394276 : Int) * 7088965351801263148462190909610732716402302812519819160258299060079287125960268816472961461060983982113748836925888671875 = (7142061114829854849602368135429423284729614776726485348127449110567704134597556134717306756632738537055536155356700394276 : Int) * 7088965351801263148462190909610732716402302812519819160258299060079287125960268816472961461060983982113748836925888671875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082F02LogY ^ 2) * q11EdgeS003G020082F02LogH1)) = q11EdgeS003G020082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F02LogY ^ 2) 0 5 q11EdgeS003G020082F02LogH1 q11EdgeS003G020082F02LogH0 q11EdgeS003G020082F02LogH1_exact hBridge32
theorem q11EdgeS003G020082F02LogP0_exact : (q11EdgeS003G020082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G020082F02LogP0 := by
  have hBridge1 : q11EdgeS003G020082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G020082F02LogP1_exact : (q11EdgeS003G020082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G020082F02LogP1 := by
  have hBridge1 : q11EdgeS003G020082F02LogP1 = N3.frac (20305118104358757481161) (915878857485371124366025) := rfl
  have hBridge2 : q11EdgeS003G020082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082F02LogY = N3.frac (-142496028381) (957015599395) := rfl
  have hInt4 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142496028381 : Int) * (-142496028381 : Int) * (915878857485371124366025 : Int) = (20305118104358757481161 : Int) * 957015599395 * 957015599395 := rfl
  have hBridge8 : (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) = N3.frac (20305118104358757481161) (915878857485371124366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F02LogY ^ 2) = (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) := pow_two q11EdgeS003G020082F02LogY
  have hBridge10 : (q11EdgeS003G020082F02LogY ^ 2) = N3.frac (20305118104358757481161) (915878857485371124366025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20305118104358757481161 : Int) * (915878857485371124366025 : Int) = (20305118104358757481161 : Int) * 1 * 915878857485371124366025 := rfl
  have hBridge15 : (q11EdgeS003G020082F02LogP0 * (q11EdgeS003G020082F02LogY ^ 2)) = N3.frac (20305118104358757481161) (915878857485371124366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20305118104358757481161 : Int) * 915878857485371124366025 = (20305118104358757481161 : Int) * 915878857485371124366025 := rfl
  have hBridge19 : (q11EdgeS003G020082F02LogP0 * (q11EdgeS003G020082F02LogY ^ 2)) = q11EdgeS003G020082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F02LogY ^ 2) 0 q11EdgeS003G020082F02LogP0 q11EdgeS003G020082F02LogP1 q11EdgeS003G020082F02LogP0_exact hBridge19
theorem q11EdgeS003G020082F02LogP2_exact : (q11EdgeS003G020082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G020082F02LogP2 := by
  have hBridge1 : q11EdgeS003G020082F02LogP2 = N3.frac (412297821231957780867464027007776985269907921) (838834081588708750445904781635189307458174300625) := rfl
  have hBridge2 : q11EdgeS003G020082F02LogP1 = N3.frac (20305118104358757481161) (915878857485371124366025) := rfl
  have hBridge3 : q11EdgeS003G020082F02LogY = N3.frac (-142496028381) (957015599395) := rfl
  have hInt4 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142496028381 : Int) * (-142496028381 : Int) * (915878857485371124366025 : Int) = (20305118104358757481161 : Int) * 957015599395 * 957015599395 := rfl
  have hBridge8 : (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) = N3.frac (20305118104358757481161) (915878857485371124366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F02LogY ^ 2) = (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) := pow_two q11EdgeS003G020082F02LogY
  have hBridge10 : (q11EdgeS003G020082F02LogY ^ 2) = N3.frac (20305118104358757481161) (915878857485371124366025) := hBridge9.trans hBridge8
  have hInt11 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (838834081588708750445904781635189307458174300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20305118104358757481161 : Int) * (20305118104358757481161 : Int) * (838834081588708750445904781635189307458174300625 : Int) = (412297821231957780867464027007776985269907921 : Int) * 915878857485371124366025 * 915878857485371124366025 := rfl
  have hBridge15 : (q11EdgeS003G020082F02LogP1 * (q11EdgeS003G020082F02LogY ^ 2)) = N3.frac (412297821231957780867464027007776985269907921) (838834081588708750445904781635189307458174300625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (838834081588708750445904781635189307458174300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (838834081588708750445904781635189307458174300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (412297821231957780867464027007776985269907921 : Int) * 838834081588708750445904781635189307458174300625 = (412297821231957780867464027007776985269907921 : Int) * 838834081588708750445904781635189307458174300625 := rfl
  have hBridge19 : (q11EdgeS003G020082F02LogP1 * (q11EdgeS003G020082F02LogY ^ 2)) = q11EdgeS003G020082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F02LogY ^ 2) 1 q11EdgeS003G020082F02LogP1 q11EdgeS003G020082F02LogP2 q11EdgeS003G020082F02LogP1_exact hBridge19
theorem q11EdgeS003G020082F02LogP3_exact : (q11EdgeS003G020082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G020082F02LogP3 := by
  have hBridge1 : q11EdgeS003G020082F02LogP3 = N3.frac (8371755954284696447488954078745064004305636400103560149468362176281) (768270400265257155801547028360943199334622943574975195169648400886265625) := rfl
  have hBridge2 : q11EdgeS003G020082F02LogP2 = N3.frac (412297821231957780867464027007776985269907921) (838834081588708750445904781635189307458174300625) := rfl
  have hBridge3 : q11EdgeS003G020082F02LogY = N3.frac (-142496028381) (957015599395) := rfl
  have hInt4 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142496028381 : Int) * (-142496028381 : Int) * (915878857485371124366025 : Int) = (20305118104358757481161 : Int) * 957015599395 * 957015599395 := rfl
  have hBridge8 : (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) = N3.frac (20305118104358757481161) (915878857485371124366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F02LogY ^ 2) = (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) := pow_two q11EdgeS003G020082F02LogY
  have hBridge10 : (q11EdgeS003G020082F02LogY ^ 2) = N3.frac (20305118104358757481161) (915878857485371124366025) := hBridge9.trans hBridge8
  have hInt11 : (838834081588708750445904781635189307458174300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (768270400265257155801547028360943199334622943574975195169648400886265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (412297821231957780867464027007776985269907921 : Int) * (20305118104358757481161 : Int) * (768270400265257155801547028360943199334622943574975195169648400886265625 : Int) = (8371755954284696447488954078745064004305636400103560149468362176281 : Int) * 838834081588708750445904781635189307458174300625 * 915878857485371124366025 := rfl
  have hBridge15 : (q11EdgeS003G020082F02LogP2 * (q11EdgeS003G020082F02LogY ^ 2)) = N3.frac (8371755954284696447488954078745064004305636400103560149468362176281) (768270400265257155801547028360943199334622943574975195169648400886265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (768270400265257155801547028360943199334622943574975195169648400886265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (768270400265257155801547028360943199334622943574975195169648400886265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8371755954284696447488954078745064004305636400103560149468362176281 : Int) * 768270400265257155801547028360943199334622943574975195169648400886265625 = (8371755954284696447488954078745064004305636400103560149468362176281 : Int) * 768270400265257155801547028360943199334622943574975195169648400886265625 := rfl
  have hBridge19 : (q11EdgeS003G020082F02LogP2 * (q11EdgeS003G020082F02LogY ^ 2)) = q11EdgeS003G020082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F02LogY ^ 2) 2 q11EdgeS003G020082F02LogP2 q11EdgeS003G020082F02LogP3 q11EdgeS003G020082F02LogP2_exact hBridge19
theorem q11EdgeS003G020082F02LogP4_exact : (q11EdgeS003G020082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G020082F02LogP4 := by
  have hBridge1 : q11EdgeS003G020082F02LogP4 = N3.frac (169989493392619416285106228367341662783126088027030605239519255639604098778846655818542241) (703642616434772488660475748284497993395189751504440000330959150169232658458330523503207875390625) := rfl
  have hBridge2 : q11EdgeS003G020082F02LogP3 = N3.frac (8371755954284696447488954078745064004305636400103560149468362176281) (768270400265257155801547028360943199334622943574975195169648400886265625) := rfl
  have hBridge3 : q11EdgeS003G020082F02LogY = N3.frac (-142496028381) (957015599395) := rfl
  have hInt4 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142496028381 : Int) * (-142496028381 : Int) * (915878857485371124366025 : Int) = (20305118104358757481161 : Int) * 957015599395 * 957015599395 := rfl
  have hBridge8 : (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) = N3.frac (20305118104358757481161) (915878857485371124366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F02LogY ^ 2) = (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) := pow_two q11EdgeS003G020082F02LogY
  have hBridge10 : (q11EdgeS003G020082F02LogY ^ 2) = N3.frac (20305118104358757481161) (915878857485371124366025) := hBridge9.trans hBridge8
  have hInt11 : (768270400265257155801547028360943199334622943574975195169648400886265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (703642616434772488660475748284497993395189751504440000330959150169232658458330523503207875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8371755954284696447488954078745064004305636400103560149468362176281 : Int) * (20305118104358757481161 : Int) * (703642616434772488660475748284497993395189751504440000330959150169232658458330523503207875390625 : Int) = (169989493392619416285106228367341662783126088027030605239519255639604098778846655818542241 : Int) * 768270400265257155801547028360943199334622943574975195169648400886265625 * 915878857485371124366025 := rfl
  have hBridge15 : (q11EdgeS003G020082F02LogP3 * (q11EdgeS003G020082F02LogY ^ 2)) = N3.frac (169989493392619416285106228367341662783126088027030605239519255639604098778846655818542241) (703642616434772488660475748284497993395189751504440000330959150169232658458330523503207875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (703642616434772488660475748284497993395189751504440000330959150169232658458330523503207875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (703642616434772488660475748284497993395189751504440000330959150169232658458330523503207875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169989493392619416285106228367341662783126088027030605239519255639604098778846655818542241 : Int) * 703642616434772488660475748284497993395189751504440000330959150169232658458330523503207875390625 = (169989493392619416285106228367341662783126088027030605239519255639604098778846655818542241 : Int) * 703642616434772488660475748284497993395189751504440000330959150169232658458330523503207875390625 := rfl
  have hBridge19 : (q11EdgeS003G020082F02LogP3 * (q11EdgeS003G020082F02LogY ^ 2)) = q11EdgeS003G020082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F02LogY ^ 2) 3 q11EdgeS003G020082F02LogP3 q11EdgeS003G020082F02LogP4 q11EdgeS003G020082F02LogP3_exact hBridge19
theorem q11EdgeS003G020082F02LogP5_exact : (q11EdgeS003G020082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G020082F02LogP5 := by
  have hBridge1 : q11EdgeS003G020082F02LogP5 = N3.frac (3451656739837249892065993497399214373659496896085924556165084753962316542754785533774089458847959583060040221801) (644451395618296649860199173600975701491118437501801741841663550916298829632751710588451041914634907464886257902353515625) := rfl
  have hBridge2 : q11EdgeS003G020082F02LogP4 = N3.frac (169989493392619416285106228367341662783126088027030605239519255639604098778846655818542241) (703642616434772488660475748284497993395189751504440000330959150169232658458330523503207875390625) := rfl
  have hBridge3 : q11EdgeS003G020082F02LogY = N3.frac (-142496028381) (957015599395) := rfl
  have hInt4 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142496028381 : Int) * (-142496028381 : Int) * (915878857485371124366025 : Int) = (20305118104358757481161 : Int) * 957015599395 * 957015599395 := rfl
  have hBridge8 : (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) = N3.frac (20305118104358757481161) (915878857485371124366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F02LogY ^ 2) = (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) := pow_two q11EdgeS003G020082F02LogY
  have hBridge10 : (q11EdgeS003G020082F02LogY ^ 2) = N3.frac (20305118104358757481161) (915878857485371124366025) := hBridge9.trans hBridge8
  have hInt11 : (703642616434772488660475748284497993395189751504440000330959150169232658458330523503207875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (644451395618296649860199173600975701491118437501801741841663550916298829632751710588451041914634907464886257902353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (169989493392619416285106228367341662783126088027030605239519255639604098778846655818542241 : Int) * (20305118104358757481161 : Int) * (644451395618296649860199173600975701491118437501801741841663550916298829632751710588451041914634907464886257902353515625 : Int) = (3451656739837249892065993497399214373659496896085924556165084753962316542754785533774089458847959583060040221801 : Int) * 703642616434772488660475748284497993395189751504440000330959150169232658458330523503207875390625 * 915878857485371124366025 := rfl
  have hBridge15 : (q11EdgeS003G020082F02LogP4 * (q11EdgeS003G020082F02LogY ^ 2)) = N3.frac (3451656739837249892065993497399214373659496896085924556165084753962316542754785533774089458847959583060040221801) (644451395618296649860199173600975701491118437501801741841663550916298829632751710588451041914634907464886257902353515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (644451395618296649860199173600975701491118437501801741841663550916298829632751710588451041914634907464886257902353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (644451395618296649860199173600975701491118437501801741841663550916298829632751710588451041914634907464886257902353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3451656739837249892065993497399214373659496896085924556165084753962316542754785533774089458847959583060040221801 : Int) * 644451395618296649860199173600975701491118437501801741841663550916298829632751710588451041914634907464886257902353515625 = (3451656739837249892065993497399214373659496896085924556165084753962316542754785533774089458847959583060040221801 : Int) * 644451395618296649860199173600975701491118437501801741841663550916298829632751710588451041914634907464886257902353515625 := rfl
  have hBridge19 : (q11EdgeS003G020082F02LogP4 * (q11EdgeS003G020082F02LogY ^ 2)) = q11EdgeS003G020082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F02LogY ^ 2) 4 q11EdgeS003G020082F02LogP4 q11EdgeS003G020082F02LogP5 q11EdgeS003G020082F02LogP4_exact hBridge19
theorem q11EdgeS003G020082F02LogP6_exact : (q11EdgeS003G020082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G020082F02LogP6 := by
  have hBridge1 : q11EdgeS003G020082F02LogP6 = N3.frac (70086297758101268474777651383145979639482418309400460817292111303970282046094489871664835939144820341715289971542612379908674518990961) (590239407923738442451395070899272546586114856437505877924211777541224125050152460541416821766802039122456043225286831035610841297966758056640625) := rfl
  have hBridge2 : q11EdgeS003G020082F02LogP5 = N3.frac (3451656739837249892065993497399214373659496896085924556165084753962316542754785533774089458847959583060040221801) (644451395618296649860199173600975701491118437501801741841663550916298829632751710588451041914634907464886257902353515625) := rfl
  have hBridge3 : q11EdgeS003G020082F02LogY = N3.frac (-142496028381) (957015599395) := rfl
  have hInt4 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142496028381 : Int) * (-142496028381 : Int) * (915878857485371124366025 : Int) = (20305118104358757481161 : Int) * 957015599395 * 957015599395 := rfl
  have hBridge8 : (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) = N3.frac (20305118104358757481161) (915878857485371124366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F02LogY ^ 2) = (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) := pow_two q11EdgeS003G020082F02LogY
  have hBridge10 : (q11EdgeS003G020082F02LogY ^ 2) = N3.frac (20305118104358757481161) (915878857485371124366025) := hBridge9.trans hBridge8
  have hInt11 : (644451395618296649860199173600975701491118437501801741841663550916298829632751710588451041914634907464886257902353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (590239407923738442451395070899272546586114856437505877924211777541224125050152460541416821766802039122456043225286831035610841297966758056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3451656739837249892065993497399214373659496896085924556165084753962316542754785533774089458847959583060040221801 : Int) * (20305118104358757481161 : Int) * (590239407923738442451395070899272546586114856437505877924211777541224125050152460541416821766802039122456043225286831035610841297966758056640625 : Int) = (70086297758101268474777651383145979639482418309400460817292111303970282046094489871664835939144820341715289971542612379908674518990961 : Int) * 644451395618296649860199173600975701491118437501801741841663550916298829632751710588451041914634907464886257902353515625 * 915878857485371124366025 := rfl
  have hBridge15 : (q11EdgeS003G020082F02LogP5 * (q11EdgeS003G020082F02LogY ^ 2)) = N3.frac (70086297758101268474777651383145979639482418309400460817292111303970282046094489871664835939144820341715289971542612379908674518990961) (590239407923738442451395070899272546586114856437505877924211777541224125050152460541416821766802039122456043225286831035610841297966758056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (590239407923738442451395070899272546586114856437505877924211777541224125050152460541416821766802039122456043225286831035610841297966758056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (590239407923738442451395070899272546586114856437505877924211777541224125050152460541416821766802039122456043225286831035610841297966758056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70086297758101268474777651383145979639482418309400460817292111303970282046094489871664835939144820341715289971542612379908674518990961 : Int) * 590239407923738442451395070899272546586114856437505877924211777541224125050152460541416821766802039122456043225286831035610841297966758056640625 = (70086297758101268474777651383145979639482418309400460817292111303970282046094489871664835939144820341715289971542612379908674518990961 : Int) * 590239407923738442451395070899272546586114856437505877924211777541224125050152460541416821766802039122456043225286831035610841297966758056640625 := rfl
  have hBridge19 : (q11EdgeS003G020082F02LogP5 * (q11EdgeS003G020082F02LogY ^ 2)) = q11EdgeS003G020082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F02LogY ^ 2) 5 q11EdgeS003G020082F02LogP5 q11EdgeS003G020082F02LogP6 q11EdgeS003G020082F02LogP5_exact hBridge19
def q11EdgeS003G020082F02LogPositive : QI := ⟨((1740369112185 : Rat) / 549755813888), ((870184556113 : Rat) / 274877906944)⟩
theorem q11EdgeS003G020082F02LogPositive_exact : logPos q11EdgeS003G020082F02LogArgument q11EdgeS003G020082F02LogK = q11EdgeS003G020082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G020082F02LogArgument q11EdgeS003G020082F02LogK q11EdgeS003G020082F02LogDown q11EdgeS003G020082F02LogUp q11EdgeS003G020082F02LogY q11EdgeS003G020082F02LogH0 q11EdgeS003G020082F02LogP6 q11EdgeS003G020082F02LogPositive
    q11EdgeS003G020082F02LogDown_exact q11EdgeS003G020082F02LogUp_exact q11EdgeS003G020082F02LogY_exact q11EdgeS003G020082F02LogH0_exact q11EdgeS003G020082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F02LogDown = N3.frac (407259785507) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G020082F02LogUp = N3.frac (814519571015) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G020082F02LogY = N3.frac (-142496028381) (957015599395) := rfl
  have hBridge7 : q11EdgeS003G020082F02LogH0 = N3.frac (7142061114829854849602368135429423284729614776726485348127449110567704134597556134717306756632738537055536155356700394276) (7088965351801263148462190909610732716402302812519819160258299060079287125960268816472961461060983982113748836925888671875) := rfl
  have hBridge8 : q11EdgeS003G020082F02LogP6 = N3.frac (70086297758101268474777651383145979639482418309400460817292111303970282046094489871664835939144820341715289971542612379908674518990961) (590239407923738442451395070899272546586114856437505877924211777541224125050152460541416821766802039122456043225286831035610841297966758056640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (407259785507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407259785506 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G020082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (957015599395 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957015599394 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-142496028381 : Int) * 1 < (0 : Int) * 957015599395 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142496028380 rfl
  have hBridge16 : q11EdgeS003G020082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G020082F02LogY) = N3.frac (142496028381) (957015599395) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-142496028381) (957015599395))
  have hInt18 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7088965351801263148462190909610732716402302812519819160258299060079287125960268816472961461060983982113748836925888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6784250425244472894943668505856035636712886374081949043971601638004944085075173526352198462468012538291083302241113456507493603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-142496028381 : Int) * (7142061114829854849602368135429423284729614776726485348127449110567704134597556134717306756632738537055536155356700394276 : Int) * (6784250425244472894943668505856035636712886374081949043971601638004944085075173526352198462468012538291083302241113456507493603515625 : Int) = (-1017715343317631496635049536390961152003293431135614234441149653664588775385624402985918003005021770570018100166880004561266785947156 : Int) * 957015599395 * 7088965351801263148462190909610732716402302812519819160258299060079287125960268816472961461060983982113748836925888671875 := rfl
  have hBridge22 : (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogH0) = N3.frac (-1017715343317631496635049536390961152003293431135614234441149653664588775385624402985918003005021770570018100166880004561266785947156) (6784250425244472894943668505856035636712886374081949043971601638004944085075173526352198462468012538291083302241113456507493603515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6784250425244472894943668505856035636712886374081949043971601638004944085075173526352198462468012538291083302241113456507493603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6784250425244472894943668505856035636712886374081949043971601638004944085075173526352198462468012538291083302241113456507493603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1017715343317631496635049536390961152003293431135614234441149653664588775385624402985918003005021770570018100166880004561266785947156 : Int) * (6784250425244472894943668505856035636712886374081949043971601638004944085075173526352198462468012538291083302241113456507493603515625 : Int) = (-2035430686635262993270099072781922304006586862271228468882299307329177550771248805971836006010043541140036200333760009122533571894312 : Int) * 1 * 6784250425244472894943668505856035636712886374081949043971601638004944085075173526352198462468012538291083302241113456507493603515625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogH0)) = N3.frac (-2035430686635262993270099072781922304006586862271228468882299307329177550771248805971836006010043541140036200333760009122533571894312) (6784250425244472894943668505856035636712886374081949043971601638004944085075173526352198462468012538291083302241113456507493603515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (590239407923738442451395070899272546586114856437505877924211777541224125050152460541416821766802039122456043225286831035610841297966758056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (564868320760686457951825566930615837840578770317854062120475232666533005356906091461178105905691936383085510011787905624345197874733876756360873094482421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142496028381 : Int) * (70086297758101268474777651383145979639482418309400460817292111303970282046094489871664835939144820341715289971542612379908674518990961 : Int) * (564868320760686457951825566930615837840578770317854062120475232666533005356906091461178105905691936383085510011787905624345197874733876756360873094482421875 : Int) = (9987019074457615025254016794157293419773734827566842103715335147937960228420855178960469509704089108282208078006580776038348438446227502138464141 : Int) * 957015599395 * 590239407923738442451395070899272546586114856437505877924211777541224125050152460541416821766802039122456043225286831035610841297966758056640625 := rfl
  have hBridge32 : ((-q11EdgeS003G020082F02LogY) * q11EdgeS003G020082F02LogP6) = N3.frac (9987019074457615025254016794157293419773734827566842103715335147937960228420855178960469509704089108282208078006580776038348438446227502138464141) (564868320760686457951825566930615837840578770317854062120475232666533005356906091461178105905691936383085510011787905624345197874733876756360873094482421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (957015599395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-142496028381 : Int) * (-142496028381 : Int) * (915878857485371124366025 : Int) = (20305118104358757481161 : Int) * 957015599395 * 957015599395 := rfl
  have hBridge37 : (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) = N3.frac (20305118104358757481161) (915878857485371124366025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G020082F02LogY ^ 2) = (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogY) := pow_two q11EdgeS003G020082F02LogY
  have hBridge39 : (q11EdgeS003G020082F02LogY ^ 2) = N3.frac (20305118104358757481161) (915878857485371124366025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 915878857485371124366025 - (20305118104358757481161 : Int) * 1) * (915878857485371124366025 : Int) = (895573739381012366884864 : Int) * 1 * 915878857485371124366025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G020082F02LogY ^ 2)) = N3.frac (895573739381012366884864) (915878857485371124366025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (564868320760686457951825566930615837840578770317854062120475232666533005356906091461178105905691936383085510011787905624345197874733876756360873094482421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (915878857485371124366025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (552345138384855990151899737506810460794139327418982928676323514583392728227939438948441582175863817229530685470344340921819163973791879850570547200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (895573739381012366884864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9987019074457615025254016794157293419773734827566842103715335147937960228420855178960469509704089108282208078006580776038348438446227502138464141 : Int) * 915878857485371124366025 * (552345138384855990151899737506810460794139327418982928676323514583392728227939438948441582175863817229530685470344340921819163973791879850570547200000000000 : Int) = (9987019074457615025254016794157293419773734827566842103715335147937960228420855178960469509704089108282208078006580776038348438446227502138464141 : Int) * 564868320760686457951825566930615837840578770317854062120475232666533005356906091461178105905691936383085510011787905624345197874733876756360873094482421875 * (895573739381012366884864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G020082F02LogY) * q11EdgeS003G020082F02LogP6) / ((1 : Rat) - (q11EdgeS003G020082F02LogY ^ 2))) = N3.frac (9987019074457615025254016794157293419773734827566842103715335147937960228420855178960469509704089108282208078006580776038348438446227502138464141) (552345138384855990151899737506810460794139327418982928676323514583392728227939438948441582175863817229530685470344340921819163973791879850570547200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (552345138384855990151899737506810460794139327418982928676323514583392728227939438948441582175863817229530685470344340921819163973791879850570547200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (276172569192427995075949868753405230397069663709491464338161757291696364113969719474220791087931908614765342735172170460909581986895939925285273600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9987019074457615025254016794157293419773734827566842103715335147937960228420855178960469509704089108282208078006580776038348438446227502138464141 : Int) * (276172569192427995075949868753405230397069663709491464338161757291696364113969719474220791087931908614765342735172170460909581986895939925285273600000000000 : Int) = (9987019074457615025254016794157293419773734827566842103715335147937960228420855178960469509704089108282208078006580776038348438446227502138464141 : Int) * 1 * 552345138384855990151899737506810460794139327418982928676323514583392728227939438948441582175863817229530685470344340921819163973791879850570547200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G020082F02LogY) * q11EdgeS003G020082F02LogP6) / ((1 : Rat) - (q11EdgeS003G020082F02LogY ^ 2)))) = N3.frac (9987019074457615025254016794157293419773734827566842103715335147937960228420855178960469509704089108282208078006580776038348438446227502138464141) (276172569192427995075949868753405230397069663709491464338161757291696364113969719474220791087931908614765342735172170460909581986895939925285273600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G020082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G020082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G020082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G020082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((814519571015 : Int) * 549755813888 - (407259785507 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G020082F02LogUp - q11EdgeS003G020082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (814519571014 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (407259785507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (814519571014 : Int) = (1 : Int) * 1099511627776 * (407259785507 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G020082F02LogUp - q11EdgeS003G020082F02LogDown) / q11EdgeS003G020082F02LogDown) = N3.frac (1) (814519571014) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6784250425244472894943668505856035636712886374081949043971601638004944085075173526352198462468012538291083302241113456507493603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (276172569192427995075949868753405230397069663709491464338161757291696364113969719474220791087931908614765342735172170460909581986895939925285273600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (607579652223341589167089711257491506873553260160881221543955866041732001050733382843285740393450198952483754017378775014001080371171067835627601920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2035430686635262993270099072781922304006586862271228468882299307329177550771248805971836006010043541140036200333760009122533571894312 : Int) * 276172569192427995075949868753405230397069663709491464338161757291696364113969719474220791087931908614765342735172170460909581986895939925285273600000000000 - (9987019074457615025254016794157293419773734827566842103715335147937960228420855178960469509704089108282208078006580776038348438446227502138464141 : Int) * 6784250425244472894943668505856035636712886374081949043971601638004944085075173526352198462468012538291083302241113456507493603515625) * (607579652223341589167089711257491506873553260160881221543955866041732001050733382843285740393450198952483754017378775014001080371171067835627601920000000000 : Int) = (-182287827150051849131428746526423553693013349712336811579759783781580955868842272562270551115802596436641210790532177501683916033134829317246946866992670467 : Int) * 6784250425244472894943668505856035636712886374081949043971601638004944085075173526352198462468012538291083302241113456507493603515625 * 276172569192427995075949868753405230397069663709491464338161757291696364113969719474220791087931908614765342735172170460909581986895939925285273600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082F02LogY) * q11EdgeS003G020082F02LogP6) / ((1 : Rat) - (q11EdgeS003G020082F02LogY ^ 2))))) = N3.frac (-182287827150051849131428746526423553693013349712336811579759783781580955868842272562270551115802596436641210790532177501683916033134829317246946866992670467) (607579652223341589167089711257491506873553260160881221543955866041732001050733382843285740393450198952483754017378775014001080371171067835627601920000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G020082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (607579652223341589167089711257491506873553260160881221543955866041732001050733382843285740393450198952483754017378775014001080371171067835627601920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5933395041243570206709860461498940496812043556258605679140194004313789072761068191828962308529787099145349160325964599746104300499717459332300800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-182287827150051849131428746526423553693013349712336811579759783781580955868842272562270551115802596436641210790532177501683916033134829317246946866992670467 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 607579652223341589167089711257491506873553260160881221543955866041732001050733382843285740393450198952483754017378775014001080371171067835627601920000000000) * (5933395041243570206709860461498940496812043556258605679140194004313789072761068191828962308529787099145349160325964599746104300499717459332300800000000000000000000 : Int) = (18783425657919480431702797411899918203526594672530037366562989874598798903673547612313147257603824692997032856810647378730439508794281082031848399095256130863286293 : Int) * 607579652223341589167089711257491506873553260160881221543955866041732001050733382843285740393450198952483754017378775014001080371171067835627601920000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082F02LogY) * q11EdgeS003G020082F02LogP6) / ((1 : Rat) - (q11EdgeS003G020082F02LogY ^ 2))))) + ((q11EdgeS003G020082F02LogK : Rat) * L2.lo)) = N3.frac (18783425657919480431702797411899918203526594672530037366562989874598798903673547612313147257603824692997032856810647378730439508794281082031848399095256130863286293) (5933395041243570206709860461498940496812043556258605679140194004313789072761068191828962308529787099145349160325964599746104300499717459332300800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6784250425244472894943668505856035636712886374081949043971601638004944085075173526352198462468012538291083302241113456507493603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (276172569192427995075949868753405230397069663709491464338161757291696364113969719474220791087931908614765342735172170460909581986895939925285273600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3037898261116707945835448556287457534367766300804406107719779330208660005253666914216428701967250994762418770086893875070005401855855339178138009600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2035430686635262993270099072781922304006586862271228468882299307329177550771248805971836006010043541140036200333760009122533571894312 : Int) * 276172569192427995075949868753405230397069663709491464338161757291696364113969719474220791087931908614765342735172170460909581986895939925285273600000000000 + (9987019074457615025254016794157293419773734827566842103715335147937960228420855178960469509704089108282208078006580776038348438446227502138464141 : Int) * 6784250425244472894943668505856035636712886374081949043971601638004944085075173526352198462468012538291083302241113456507493603515625) * (3037898261116707945835448556287457534367766300804406107719779330208660005253666914216428701967250994762418770086893875070005401855855339178138009600000000000 : Int) = (-911439135530544826019076202076529398993606293326661891692328392626167406089576237786093941641882652969716093570452309792274803092830480940417729287917141233 : Int) * 6784250425244472894943668505856035636712886374081949043971601638004944085075173526352198462468012538291083302241113456507493603515625 * 276172569192427995075949868753405230397069663709491464338161757291696364113969719474220791087931908614765342735172170460909581986895939925285273600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082F02LogY) * q11EdgeS003G020082F02LogP6) / ((1 : Rat) - (q11EdgeS003G020082F02LogY ^ 2))))) = N3.frac (-911439135530544826019076202076529398993606293326661891692328392626167406089576237786093941641882652969716093570452309792274803092830480940417729287917141233) (3037898261116707945835448556287457534367766300804406107719779330208660005253666914216428701967250994762418770086893875070005401855855339178138009600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3037898261116707945835448556287457534367766300804406107719779330208660005253666914216428701967250994762418770086893875070005401855855339178138009600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (814519571014 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3037898261116707945835448556287457534367766300804406107719779330208660005253666914216428701967250994762418770086893875070005401855855339178138009600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-911439135530544826019076202076529398993606293326661891692328392626167406089576237786093941641882652969716093570452309792274803092830480940417729287917141233 : Int) * 814519571014 + (1 : Int) * 3037898261116707945835448556287457534367766300804406107719779330208660005253666914216428701967250994762418770086893875070005401855855339178138009600000000000) * (3037898261116707945835448556287457534367766300804406107719779330208660005253666914216428701967250994762418770086893875070005401855855339178138009600000000000 : Int) = (-911439135526815144904925916778796086994256935561043666550767305500689454731115915798035508106240069088243889116298306526798033070132854904446042887917141233 : Int) * 3037898261116707945835448556287457534367766300804406107719779330208660005253666914216428701967250994762418770086893875070005401855855339178138009600000000000 * 814519571014 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082F02LogY) * q11EdgeS003G020082F02LogP6) / ((1 : Rat) - (q11EdgeS003G020082F02LogY ^ 2))))) + ((q11EdgeS003G020082F02LogUp - q11EdgeS003G020082F02LogDown) / q11EdgeS003G020082F02LogDown)) = N3.frac (-911439135526815144904925916778796086994256935561043666550767305500689454731115915798035508106240069088243889116298306526798033070132854904446042887917141233) (3037898261116707945835448556287457534367766300804406107719779330208660005253666914216428701967250994762418770086893875070005401855855339178138009600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G020082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3037898261116707945835448556287457534367766300804406107719779330208660005253666914216428701967250994762418770086893875070005401855855339178138009600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5933395041243570206709860461498940496812043556258605679140194004313789072761068191828962308529787099145349160325964599746104300499717459332300800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-911439135526815144904925916778796086994256935561043666550767305500689454731115915798035508106240069088243889116298306526798033070132854904446042887917141233 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 3037898261116707945835448556287457534367766300804406107719779330208660005253666914216428701967250994762418770086893875070005401855855339178138009600000000000) * (5933395041243570206709860461498940496812043556258605679140194004313789072761068191828962308529787099145349160325964599746104300499717459332300800000000000000000000 : Int) = (18783425658355894691014139808694654963682819390854407833398674337316059362954200627282601451937889629844775646549316980205895838766889990346572458580266849218541547 : Int) * 3037898261116707945835448556287457534367766300804406107719779330208660005253666914216428701967250994762418770086893875070005401855855339178138009600000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082F02LogY) * q11EdgeS003G020082F02LogP6) / ((1 : Rat) - (q11EdgeS003G020082F02LogY ^ 2))))) + ((q11EdgeS003G020082F02LogUp - q11EdgeS003G020082F02LogDown) / q11EdgeS003G020082F02LogDown)) + ((q11EdgeS003G020082F02LogK : Rat) * L2.hi)) = N3.frac (18783425658355894691014139808694654963682819390854407833398674337316059362954200627282601451937889629844775646549316980205895838766889990346572458580266849218541547) (5933395041243570206709860461498940496812043556258605679140194004313789072761068191828962308529787099145349160325964599746104300499717459332300800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5933395041243570206709860461498940496812043556258605679140194004313789072761068191828962308529787099145349160325964599746104300499717459332300800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3480738224370 : Int) * 5933395041243570206709860461498940496812043556258605679140194004313789072761068191828962308529787099145349160325964599746104300499717459332300800000000000000000000 ≤ (18783425657919480431702797411899918203526594672530037366562989874598798903673547612313147257603824692997032856810647378730439508794281082031848399095256130863286293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4624197019008415282548123250941638456991725021340564585033200083517330035837913321944428787195283473361955868520268888094406541519846384554258125135584133138874368 rfl
  have hInt115 : (18783425657919480431702797411899918203526594672530037366562989874598798903673547612313147257603824692997032856810647378730439508794281082031848399095256130863286293 : Int) * 1099511627776 < ((3480738224370 : Int)+1) * 5933395041243570206709860461498940496812043556258605679140194004313789072761068191828962308529787099145349160325964599746104300499717459332300800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1309198022235154924161737210557302039820318534918041094106993920796459036923154869884533521334503625783393291805695711651697758979871074778042674864415866861125631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082F02LogY) * q11EdgeS003G020082F02LogP6) / ((1 : Rat) - (q11EdgeS003G020082F02LogY ^ 2))))) + ((q11EdgeS003G020082F02LogK : Rat) * L2.lo))) = N3.frac (3480738224370) 1099511627776 := root129_rdn_cert (3480738224370 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5933395041243570206709860461498940496812043556258605679140194004313789072761068191828962308529787099145349160325964599746104300499717459332300800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3480738224452 : Int)-1) * 5933395041243570206709860461498940496812043556258605679140194004313789072761068191828962308529787099145349160325964599746104300499717459332300800000000000000000000 < (18783425658355894691014139808694654963682819390854407833398674337316059362954200627282601451937889629844775646549316980205895838766889990346572458580266849218541547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3861751318350672018511725978322598318891864125357952100044517369132577655498065914316856836630845459520597053045336989246156475603323731272680536729369902655209471 rfl
  have hInt119 : (18783425658355894691014139808694654963682819390854407833398674337316059362954200627282601451937889629844775646549316980205895838766889990346572458580266849218541547 : Int) * 1099511627776 ≤ (3480738224452 : Int) * 5933395041243570206709860461498940496812043556258605679140194004313789072761068191828962308529787099145349160325964599746104300499717459332300800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2071643722892898188198134483176342177920179430900653579095676635181211417263002277512105471898941639624752107280627610499947824896393728059620263270630097344790528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082F02LogY) * q11EdgeS003G020082F02LogP6) / ((1 : Rat) - (q11EdgeS003G020082F02LogY ^ 2))))) + ((q11EdgeS003G020082F02LogUp - q11EdgeS003G020082F02LogDown) / q11EdgeS003G020082F02LogDown)) + ((q11EdgeS003G020082F02LogK : Rat) * L2.hi))) = N3.frac (3480738224452) 1099511627776 := root129_rup_cert (3480738224452 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G020082F02LogPositive.lo = N3.frac (1740369112185) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G020082F02LogPositive.hi = N3.frac (870184556113) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3480738224370 : Int) * 549755813888 = (1740369112185 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082F02LogY) * q11EdgeS003G020082F02LogP6) / ((1 : Rat) - (q11EdgeS003G020082F02LogY ^ 2))))) + ((q11EdgeS003G020082F02LogK : Rat) * L2.lo))) = q11EdgeS003G020082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3480738224452 : Int) * 274877906944 = (870184556113 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G020082F02LogY * q11EdgeS003G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082F02LogY) * q11EdgeS003G020082F02LogP6) / ((1 : Rat) - (q11EdgeS003G020082F02LogY ^ 2))))) + ((q11EdgeS003G020082F02LogUp - q11EdgeS003G020082F02LogDown) / q11EdgeS003G020082F02LogDown)) + ((q11EdgeS003G020082F02LogK : Rat) * L2.hi))) = q11EdgeS003G020082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G020082F02LogValue : QI := ⟨((1740369112185 : Rat) / 549755813888), ((870184556113 : Rat) / 274877906944)⟩
theorem q11EdgeS003G020082F02LogValue_exact : logI q11EdgeS003G020082F02LogArgument = q11EdgeS003G020082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G020082F02LogArgument q11EdgeS003G020082F02LogK q11EdgeS003G020082F02LogPositive q11EdgeS003G020082F02LogValue q11EdgeS003G020082F02LogK_exact q11EdgeS003G020082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F02LogArgument = N3.frac (38451365961298225309921245584563465867414361) (1622034535864611819557033574258384025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1622034535864611819557033574258384025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1622034535864611819557033574258384024999999 rfl
  have hInt7 : (0 : Int) * 1622034535864611819557033574258384025000000 < (38451365961298225309921245584563465867414361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38451365961298225309921245584563465867414360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G020082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082F02LogPositive.lo = N3.frac (1740369112185) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G020082F02LogPositive.hi = N3.frac (870184556113) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G020082F02LogValue.lo = N3.frac (1740369112185) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G020082F02LogValue.hi = N3.frac (870184556113) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1740369112185 : Int) * 549755813888 = (1740369112185 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G020082F02LogPositive.lo = q11EdgeS003G020082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (870184556113 : Int) * 274877906944 = (870184556113 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G020082F02LogPositive.hi = q11EdgeS003G020082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G020082F02AtanMagnitude : Rat := ((6188434593593181759269 : Rat) / 393247049725000000000)
def q11EdgeS003G020082F02AtanReduced : Rat := ((393247049725000000000 : Rat) / 6188434593593181759269)
def q11EdgeS003G020082F02AtanRatio : Rat := ((393247049725000000000 : Rat) / 6188434593593181759269)
def q11EdgeS003G020082F02AtanDown : Rat := ((34934497345 : Rat) / 549755813888)
def q11EdgeS003G020082F02AtanUp : Rat := ((69868994691 : Rat) / 1099511627776)
def q11EdgeS003G020082F02AtanIndex : Nat := 0
theorem q11EdgeS003G020082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G020082F02AtanArgument = q11EdgeS003G020082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G020082F02AtanArgument = N3.frac (6188434593593181759269) (393247049725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (0 : Int) * 393247049725000000000 ≤ (6188434593593181759269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6188434593593181759269 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G020082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G020082F02AtanMagnitude = N3.frac (6188434593593181759269) (393247049725000000000) := rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6188434593593181759269 : Int) * 393247049725000000000 = (6188434593593181759269 : Int) * 393247049725000000000 := rfl
  have hBridge11 : q11EdgeS003G020082F02AtanArgument = q11EdgeS003G020082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G020082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G020082F02AtanMagnitude = q11EdgeS003G020082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G020082F02AtanMagnitude = N3.frac (6188434593593181759269) (393247049725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (1 : Int) * 393247049725000000000 < (6188434593593181759269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5795187543868181759268 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G020082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6188434593593181759269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6188434593593181759269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 393247049725000000000 * (6188434593593181759269 : Int) = (393247049725000000000 : Int) * 1 * (6188434593593181759269 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G020082F02AtanMagnitude) = N3.frac (393247049725000000000) (6188434593593181759269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G020082F02AtanReduced = N3.frac (393247049725000000000) (6188434593593181759269) := rfl
  have hInt14 : (6188434593593181759269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6188434593593181759269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (393247049725000000000 : Int) * 6188434593593181759269 = (393247049725000000000 : Int) * 6188434593593181759269 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G020082F02AtanMagnitude) = q11EdgeS003G020082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G020082F02AtanIndex_exact : atIdx q11EdgeS003G020082F02AtanReduced = q11EdgeS003G020082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G020082F02AtanReduced = N3.frac (393247049725000000000) (6188434593593181759269) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6188434593593181759269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6188434593593181759268 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (393247049725000000000 : Int) * 8 < (1 : Int) * 6188434593593181759269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3042458195793181759268 rfl
  have hBridge13 : q11EdgeS003G020082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G020082F02AtanIndex]
theorem q11EdgeS003G020082F02AtanRatio_exact : (q11EdgeS003G020082F02AtanReduced - (q11EdgeS003G020082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G020082F02AtanReduced * ((q11EdgeS003G020082F02AtanIndex : Rat) / 4)) = q11EdgeS003G020082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G020082F02AtanReduced = N3.frac (393247049725000000000) (6188434593593181759269) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G020082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G020082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G020082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G020082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6188434593593181759269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6188434593593181759269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((393247049725000000000 : Int) * 1 - (0 : Int) * 6188434593593181759269) * (6188434593593181759269 : Int) = (393247049725000000000 : Int) * 6188434593593181759269 * 1 := rfl
  have hBridge16 : (q11EdgeS003G020082F02AtanReduced - ((q11EdgeS003G020082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (393247049725000000000) (6188434593593181759269) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6188434593593181759269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (393247049725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6188434593593181759269 * 1 := rfl
  have hBridge22 : (q11EdgeS003G020082F02AtanReduced * ((q11EdgeS003G020082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G020082F02AtanReduced * ((q11EdgeS003G020082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6188434593593181759269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6188434593593181759269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (393247049725000000000 : Int) * 1 * (6188434593593181759269 : Int) = (393247049725000000000 : Int) * 6188434593593181759269 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082F02AtanReduced - ((q11EdgeS003G020082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082F02AtanReduced * ((q11EdgeS003G020082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (393247049725000000000) (6188434593593181759269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G020082F02AtanRatio = N3.frac (393247049725000000000) (6188434593593181759269) := rfl
  have hInt35 : (6188434593593181759269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6188434593593181759269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (393247049725000000000 : Int) * 6188434593593181759269 = (393247049725000000000 : Int) * 6188434593593181759269 := rfl
  have hBridge38 : ((q11EdgeS003G020082F02AtanReduced - ((q11EdgeS003G020082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082F02AtanReduced * ((q11EdgeS003G020082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G020082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G020082F02AtanDown_exact : rdn q11EdgeS003G020082F02AtanRatio = q11EdgeS003G020082F02AtanDown := by
  have hBridge1 : q11EdgeS003G020082F02AtanRatio = N3.frac (393247049725000000000) (6188434593593181759269) := rfl
  have hInt2 : 0 < (6188434593593181759269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (69868994690 : Int) * 6188434593593181759269 ≤ (393247049725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2070038803029380718390 rfl
  have hInt4 : (393247049725000000000 : Int) * 1099511627776 < ((69868994690 : Int)+1) * 6188434593593181759269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4118395790563801040878 rfl
  have hBridge5 : (rdn q11EdgeS003G020082F02AtanRatio) = N3.frac (69868994690) 1099511627776 := root129_rdn_cert (69868994690 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082F02AtanDown = N3.frac (34934497345) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69868994690 : Int) * 549755813888 = (34934497345 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G020082F02AtanRatio) = q11EdgeS003G020082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G020082F02AtanUp_exact : rup q11EdgeS003G020082F02AtanRatio = q11EdgeS003G020082F02AtanUp := by
  have hBridge1 : q11EdgeS003G020082F02AtanRatio = N3.frac (393247049725000000000) (6188434593593181759269) := rfl
  have hInt2 : 0 < (6188434593593181759269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((69868994691 : Int)-1) * 6188434593593181759269 < (393247049725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2070038803029380718389 rfl
  have hInt4 : (393247049725000000000 : Int) * 1099511627776 ≤ (69868994691 : Int) * 6188434593593181759269 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4118395790563801040879 rfl
  have hBridge5 : (rup q11EdgeS003G020082F02AtanRatio) = N3.frac (69868994691) 1099511627776 := root129_rup_cert (69868994691 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082F02AtanUp = N3.frac (69868994691) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69868994691 : Int) * 1099511627776 = (69868994691 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G020082F02AtanRatio) = q11EdgeS003G020082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G020082F02AtanH0 : Rat := ((158655566574821467217287296875741149840524418342130295334771324375364373110275037421822153511591791543276413303447423587 : Rat) / (63 * 2 ^ 390))
def q11EdgeS003G020082F02AtanH1 : Rat := ((174794386789900347281329543299160685423257341649492982983829798846609870902495192475930278647581 : Rat) / (63 * 2 ^ 312))
def q11EdgeS003G020082F02AtanH2 : Rat := ((1734239282390940468612158321615621461308864980657333822643817306204873967 : Rat) / (315 * 2 ^ 234))
def q11EdgeS003G020082F02AtanH3 : Rat := ((819521258037823450104908084480169179569392376349 : Rat) / (63 * 2 ^ 156))
def q11EdgeS003G020082F02AtanH4 : Rat := ((301232930181590902000069 : Rat) / (9 * 2 ^ 78))
def q11EdgeS003G020082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082F02AtanP1 : Rat := ((1220419104747812049025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G020082F02AtanP2 : Rat := ((1489422791233451038222212007866969003450625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G020082F02AtanP3 : Rat := ((1817720029468115680271843559554013217257942180826574176666890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G020082F02AtanP4 : Rat := ((2218380251045644274876048761148898551494431372367767870276241866252919823156812890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G020082F02AtanP5 : Rat := ((2707353639971351730097994284137967132772302435369466823170102587836513070739962011316149391626814462890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G020082F02AtanP6 : Rat := ((3304106105529567337057312696028339130223373631547182322251621657792110342606230935985738665892331922800673114127743105712890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G020082F02AtanH6_exact : hsum (-q11EdgeS003G020082F02AtanDown ^ 2) 6 0 = q11EdgeS003G020082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G020082F02AtanDown = N3.frac (34934497345) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34934497345 : Int) * (34934497345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1220419104747812049025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F02AtanDown ^ 2) = (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) := pow_two q11EdgeS003G020082F02AtanDown
  have hBridge8 : (q11EdgeS003G020082F02AtanDown ^ 2) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F02AtanDown ^ 2)) = N3.frac (-1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G020082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G020082F02AtanH5_exact : hsum (-q11EdgeS003G020082F02AtanDown ^ 2) 5 1 = q11EdgeS003G020082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G020082F02AtanDown = N3.frac (34934497345) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34934497345 : Int) * (34934497345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1220419104747812049025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F02AtanDown ^ 2) = (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) := pow_two q11EdgeS003G020082F02AtanDown
  have hBridge8 : (q11EdgeS003G020082F02AtanDown ^ 2) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F02AtanDown ^ 2)) = N3.frac (-1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1220419104747812049025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F02AtanDown ^ 2)) * q11EdgeS003G020082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082F02AtanDown ^ 2)) * q11EdgeS003G020082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082F02AtanDown ^ 2)) * q11EdgeS003G020082F02AtanH6)) = q11EdgeS003G020082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F02AtanDown ^ 2) 5 0 q11EdgeS003G020082F02AtanH6 q11EdgeS003G020082F02AtanH5 q11EdgeS003G020082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_61b1ebcc46ca0ccd : q11EdgeS003G020082F02AtanH4 = N3.frac (301232930181590902000069) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G020082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F02AtanH4_exact : hsum (-q11EdgeS003G020082F02AtanDown ^ 2) 4 2 = q11EdgeS003G020082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G020082F02AtanDown = N3.frac (34934497345) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34934497345 : Int) * (34934497345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1220419104747812049025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F02AtanDown ^ 2) = (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) := pow_two q11EdgeS003G020082F02AtanDown
  have hBridge8 : (q11EdgeS003G020082F02AtanDown ^ 2) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F02AtanDown ^ 2)) = N3.frac (-1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F02AtanH4 = N3.frac (301232930181590902000069) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_61b1ebcc46ca0ccd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1220419104747812049025 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-110947191340710186275 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F02AtanDown ^ 2)) * q11EdgeS003G020082F02AtanH5) = N3.frac (-110947191340710186275) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-110947191340710186275 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301232930181590902000069 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082F02AtanDown ^ 2)) * q11EdgeS003G020082F02AtanH5)) = N3.frac (301232930181590902000069) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301232930181590902000069 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301232930181590902000069 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082F02AtanDown ^ 2)) * q11EdgeS003G020082F02AtanH5)) = q11EdgeS003G020082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F02AtanDown ^ 2) 4 1 q11EdgeS003G020082F02AtanH5 q11EdgeS003G020082F02AtanH4 q11EdgeS003G020082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6f96883f3cafba89 : q11EdgeS003G020082F02AtanH3 = N3.frac (819521258037823450104908084480169179569392376349) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G020082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F02AtanH3_exact : hsum (-q11EdgeS003G020082F02AtanDown ^ 2) 3 3 = q11EdgeS003G020082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G020082F02AtanDown = N3.frac (34934497345) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34934497345 : Int) * (34934497345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1220419104747812049025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F02AtanDown ^ 2) = (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) := pow_two q11EdgeS003G020082F02AtanDown
  have hBridge8 : (q11EdgeS003G020082F02AtanDown ^ 2) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F02AtanDown ^ 2)) = N3.frac (-1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F02AtanH3 = N3.frac (819521258037823450104908084480169179569392376349) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6f96883f3cafba89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F02AtanH4 = N3.frac (301232930181590902000069) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_61b1ebcc46ca0ccd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1220419104747812049025 : Int) * (301232930181590902000069 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-367630422972777340666376274677145569581382725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F02AtanDown ^ 2)) * q11EdgeS003G020082F02AtanH4) = N3.frac (-367630422972777340666376274677145569581382725) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-367630422972777340666376274677145569581382725 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (819521258037823450104908084480169179569392376349 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082F02AtanDown ^ 2)) * q11EdgeS003G020082F02AtanH4)) = N3.frac (819521258037823450104908084480169179569392376349) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (819521258037823450104908084480169179569392376349 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (819521258037823450104908084480169179569392376349 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082F02AtanDown ^ 2)) * q11EdgeS003G020082F02AtanH4)) = q11EdgeS003G020082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F02AtanDown ^ 2) 3 2 q11EdgeS003G020082F02AtanH4 q11EdgeS003G020082F02AtanH3 q11EdgeS003G020082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_48ba6d0578b2f0a5 : q11EdgeS003G020082F02AtanH2 = N3.frac (1734239282390940468612158321615621461308864980657333822643817306204873967) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G020082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F02AtanH2_exact : hsum (-q11EdgeS003G020082F02AtanDown ^ 2) 2 4 = q11EdgeS003G020082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G020082F02AtanDown = N3.frac (34934497345) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34934497345 : Int) * (34934497345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1220419104747812049025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F02AtanDown ^ 2) = (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) := pow_two q11EdgeS003G020082F02AtanDown
  have hBridge8 : (q11EdgeS003G020082F02AtanDown ^ 2) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F02AtanDown ^ 2)) = N3.frac (-1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F02AtanH2 = N3.frac (1734239282390940468612158321615621461308864980657333822643817306204873967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_48ba6d0578b2f0a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F02AtanH3 = N3.frac (819521258037823450104908084480169179569392376349) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6f96883f3cafba89
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1220419104747812049025 : Int) * (819521258037823450104908084480169179569392376349 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-1000159400056321164280031135637790541762896065920717851427759638509725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F02AtanDown ^ 2)) * q11EdgeS003G020082F02AtanH3) = N3.frac (-1000159400056321164280031135637790541762896065920717851427759638509725) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-1000159400056321164280031135637790541762896065920717851427759638509725 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1734239282390940468612158321615621461308864980657333822643817306204873967 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082F02AtanDown ^ 2)) * q11EdgeS003G020082F02AtanH3)) = N3.frac (1734239282390940468612158321615621461308864980657333822643817306204873967) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1734239282390940468612158321615621461308864980657333822643817306204873967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1734239282390940468612158321615621461308864980657333822643817306204873967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082F02AtanDown ^ 2)) * q11EdgeS003G020082F02AtanH3)) = q11EdgeS003G020082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F02AtanDown ^ 2) 2 3 q11EdgeS003G020082F02AtanH3 q11EdgeS003G020082F02AtanH2 q11EdgeS003G020082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_91dfe51f08d41beb : q11EdgeS003G020082F02AtanH1 = N3.frac (174794386789900347281329543299160685423257341649492982983829798846609870902495192475930278647581) (((63 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G020082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F02AtanH1_exact : hsum (-q11EdgeS003G020082F02AtanDown ^ 2) 1 5 = q11EdgeS003G020082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G020082F02AtanDown = N3.frac (34934497345) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34934497345 : Int) * (34934497345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1220419104747812049025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F02AtanDown ^ 2) = (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) := pow_two q11EdgeS003G020082F02AtanDown
  have hBridge8 : (q11EdgeS003G020082F02AtanDown ^ 2) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F02AtanDown ^ 2)) = N3.frac (-1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F02AtanH1 = N3.frac (174794386789900347281329543299160685423257341649492982983829798846609870902495192475930278647581) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_91dfe51f08d41beb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F02AtanH2 = N3.frac (1734239282390940468612158321615621461308864980657333822643817306204873967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_48ba6d0578b2f0a5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1220419104747812049025 : Int) * (1734239282390940468612158321615621461308864980657333822643817306204873967 : Int) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (-423299750486807915137081035060386477745763700076189550888458045056590977947977643140830046435 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F02AtanDown ^ 2)) * q11EdgeS003G020082F02AtanH2) = N3.frac (-423299750486807915137081035060386477745763700076189550888458045056590977947977643140830046435) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 312 : Nat) : Int) + (-423299750486807915137081035060386477745763700076189550888458045056590977947977643140830046435 : Int) * 3) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (174794386789900347281329543299160685423257341649492982983829798846609870902495192475930278647581 : Int) * 3 * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082F02AtanDown ^ 2)) * q11EdgeS003G020082F02AtanH2)) = N3.frac (174794386789900347281329543299160685423257341649492982983829798846609870902495192475930278647581) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (174794386789900347281329543299160685423257341649492982983829798846609870902495192475930278647581 : Int) * ((63 * 2 ^ 312 : Nat) : Int) = (174794386789900347281329543299160685423257341649492982983829798846609870902495192475930278647581 : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082F02AtanDown ^ 2)) * q11EdgeS003G020082F02AtanH2)) = q11EdgeS003G020082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F02AtanDown ^ 2) 1 4 q11EdgeS003G020082F02AtanH2 q11EdgeS003G020082F02AtanH1 q11EdgeS003G020082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_237febc3c1a77492 : q11EdgeS003G020082F02AtanH0 = N3.frac (158655566574821467217287296875741149840524418342130295334771324375364373110275037421822153511591791543276413303447423587) (((63 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G020082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F02AtanH0_exact : hsum (-q11EdgeS003G020082F02AtanDown ^ 2) 0 6 = q11EdgeS003G020082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G020082F02AtanDown = N3.frac (34934497345) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34934497345 : Int) * (34934497345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1220419104747812049025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F02AtanDown ^ 2) = (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) := pow_two q11EdgeS003G020082F02AtanDown
  have hBridge8 : (q11EdgeS003G020082F02AtanDown ^ 2) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F02AtanDown ^ 2)) = N3.frac (-1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F02AtanH0 = N3.frac (158655566574821467217287296875741149840524418342130295334771324375364373110275037421822153511591791543276413303447423587) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_237febc3c1a77492
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F02AtanH1 = N3.frac (174794386789900347281329543299160685423257341649492982983829798846609870902495192475930278647581) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_91dfe51f08d41beb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1220419104747812049025 : Int) * (174794386789900347281329543299160685423257341649492982983829798846609870902495192475930278647581 : Int) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (-213322409041072966621792808037901021557090396386385630396194630554377072401715763400168028104188320455910753469658525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F02AtanDown ^ 2)) * q11EdgeS003G020082F02AtanH1) = N3.frac (-213322409041072966621792808037901021557090396386385630396194630554377072401715763400168028104188320455910753469658525) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 390 : Nat) : Int) + (-213322409041072966621792808037901021557090396386385630396194630554377072401715763400168028104188320455910753469658525 : Int) * 1) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (158655566574821467217287296875741149840524418342130295334771324375364373110275037421822153511591791543276413303447423587 : Int) * 1 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082F02AtanDown ^ 2)) * q11EdgeS003G020082F02AtanH1)) = N3.frac (158655566574821467217287296875741149840524418342130295334771324375364373110275037421822153511591791543276413303447423587) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (158655566574821467217287296875741149840524418342130295334771324375364373110275037421822153511591791543276413303447423587 : Int) * ((63 * 2 ^ 390 : Nat) : Int) = (158655566574821467217287296875741149840524418342130295334771324375364373110275037421822153511591791543276413303447423587 : Int) * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082F02AtanDown ^ 2)) * q11EdgeS003G020082F02AtanH1)) = q11EdgeS003G020082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F02AtanDown ^ 2) 0 5 q11EdgeS003G020082F02AtanH1 q11EdgeS003G020082F02AtanH0 q11EdgeS003G020082F02AtanH1_exact hBridge33
theorem q11EdgeS003G020082F02AtanP0_exact : (q11EdgeS003G020082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G020082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G020082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_62d030fc1b55e0aa : q11EdgeS003G020082F02AtanP1 = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G020082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F02AtanP1_exact : (q11EdgeS003G020082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G020082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G020082F02AtanP1 = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_62d030fc1b55e0aa
  have hBridge2 : q11EdgeS003G020082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082F02AtanDown = N3.frac (34934497345) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34934497345 : Int) * (34934497345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1220419104747812049025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F02AtanDown ^ 2) = (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) := pow_two q11EdgeS003G020082F02AtanDown
  have hBridge10 : (q11EdgeS003G020082F02AtanDown ^ 2) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1220419104747812049025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1220419104747812049025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F02AtanP0 * (q11EdgeS003G020082F02AtanDown ^ 2)) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1220419104747812049025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1220419104747812049025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F02AtanP0 * (q11EdgeS003G020082F02AtanDown ^ 2)) = q11EdgeS003G020082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F02AtanDown ^ 2) 0 q11EdgeS003G020082F02AtanP0 q11EdgeS003G020082F02AtanP1 q11EdgeS003G020082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8a53af80c8a36817 : q11EdgeS003G020082F02AtanP2 = N3.frac (1489422791233451038222212007866969003450625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G020082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F02AtanP2_exact : (q11EdgeS003G020082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G020082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G020082F02AtanP2 = N3.frac (1489422791233451038222212007866969003450625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8a53af80c8a36817
  have hBridge2 : q11EdgeS003G020082F02AtanP1 = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_62d030fc1b55e0aa
  have hBridge3 : q11EdgeS003G020082F02AtanDown = N3.frac (34934497345) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34934497345 : Int) * (34934497345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1220419104747812049025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F02AtanDown ^ 2) = (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) := pow_two q11EdgeS003G020082F02AtanDown
  have hBridge10 : (q11EdgeS003G020082F02AtanDown ^ 2) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1220419104747812049025 : Int) * (1220419104747812049025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1489422791233451038222212007866969003450625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F02AtanP1 * (q11EdgeS003G020082F02AtanDown ^ 2)) = N3.frac (1489422791233451038222212007866969003450625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1489422791233451038222212007866969003450625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1489422791233451038222212007866969003450625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F02AtanP1 * (q11EdgeS003G020082F02AtanDown ^ 2)) = q11EdgeS003G020082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F02AtanDown ^ 2) 1 q11EdgeS003G020082F02AtanP1 q11EdgeS003G020082F02AtanP2 q11EdgeS003G020082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d291fef078b2c571 : q11EdgeS003G020082F02AtanP3 = N3.frac (1817720029468115680271843559554013217257942180826574176666890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G020082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F02AtanP3_exact : (q11EdgeS003G020082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G020082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G020082F02AtanP3 = N3.frac (1817720029468115680271843559554013217257942180826574176666890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d291fef078b2c571
  have hBridge2 : q11EdgeS003G020082F02AtanP2 = N3.frac (1489422791233451038222212007866969003450625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8a53af80c8a36817
  have hBridge3 : q11EdgeS003G020082F02AtanDown = N3.frac (34934497345) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34934497345 : Int) * (34934497345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1220419104747812049025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F02AtanDown ^ 2) = (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) := pow_two q11EdgeS003G020082F02AtanDown
  have hBridge10 : (q11EdgeS003G020082F02AtanDown ^ 2) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1489422791233451038222212007866969003450625 : Int) * (1220419104747812049025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1817720029468115680271843559554013217257942180826574176666890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F02AtanP2 * (q11EdgeS003G020082F02AtanDown ^ 2)) = N3.frac (1817720029468115680271843559554013217257942180826574176666890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1817720029468115680271843559554013217257942180826574176666890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1817720029468115680271843559554013217257942180826574176666890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F02AtanP2 * (q11EdgeS003G020082F02AtanDown ^ 2)) = q11EdgeS003G020082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F02AtanDown ^ 2) 2 q11EdgeS003G020082F02AtanP2 q11EdgeS003G020082F02AtanP3 q11EdgeS003G020082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0c3ccb9afff8e5b5 : q11EdgeS003G020082F02AtanP4 = N3.frac (2218380251045644274876048761148898551494431372367767870276241866252919823156812890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G020082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F02AtanP4_exact : (q11EdgeS003G020082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G020082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G020082F02AtanP4 = N3.frac (2218380251045644274876048761148898551494431372367767870276241866252919823156812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0c3ccb9afff8e5b5
  have hBridge2 : q11EdgeS003G020082F02AtanP3 = N3.frac (1817720029468115680271843559554013217257942180826574176666890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d291fef078b2c571
  have hBridge3 : q11EdgeS003G020082F02AtanDown = N3.frac (34934497345) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34934497345 : Int) * (34934497345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1220419104747812049025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F02AtanDown ^ 2) = (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) := pow_two q11EdgeS003G020082F02AtanDown
  have hBridge10 : (q11EdgeS003G020082F02AtanDown ^ 2) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1817720029468115680271843559554013217257942180826574176666890625 : Int) * (1220419104747812049025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2218380251045644274876048761148898551494431372367767870276241866252919823156812890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F02AtanP3 * (q11EdgeS003G020082F02AtanDown ^ 2)) = N3.frac (2218380251045644274876048761148898551494431372367767870276241866252919823156812890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2218380251045644274876048761148898551494431372367767870276241866252919823156812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2218380251045644274876048761148898551494431372367767870276241866252919823156812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F02AtanP3 * (q11EdgeS003G020082F02AtanDown ^ 2)) = q11EdgeS003G020082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F02AtanDown ^ 2) 3 q11EdgeS003G020082F02AtanP3 q11EdgeS003G020082F02AtanP4 q11EdgeS003G020082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f48f8f7d42d40576 : q11EdgeS003G020082F02AtanP5 = N3.frac (2707353639971351730097994284137967132772302435369466823170102587836513070739962011316149391626814462890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G020082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F02AtanP5_exact : (q11EdgeS003G020082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G020082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G020082F02AtanP5 = N3.frac (2707353639971351730097994284137967132772302435369466823170102587836513070739962011316149391626814462890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f48f8f7d42d40576
  have hBridge2 : q11EdgeS003G020082F02AtanP4 = N3.frac (2218380251045644274876048761148898551494431372367767870276241866252919823156812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0c3ccb9afff8e5b5
  have hBridge3 : q11EdgeS003G020082F02AtanDown = N3.frac (34934497345) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34934497345 : Int) * (34934497345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1220419104747812049025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F02AtanDown ^ 2) = (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) := pow_two q11EdgeS003G020082F02AtanDown
  have hBridge10 : (q11EdgeS003G020082F02AtanDown ^ 2) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2218380251045644274876048761148898551494431372367767870276241866252919823156812890625 : Int) * (1220419104747812049025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2707353639971351730097994284137967132772302435369466823170102587836513070739962011316149391626814462890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F02AtanP4 * (q11EdgeS003G020082F02AtanDown ^ 2)) = N3.frac (2707353639971351730097994284137967132772302435369466823170102587836513070739962011316149391626814462890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2707353639971351730097994284137967132772302435369466823170102587836513070739962011316149391626814462890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2707353639971351730097994284137967132772302435369466823170102587836513070739962011316149391626814462890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F02AtanP4 * (q11EdgeS003G020082F02AtanDown ^ 2)) = q11EdgeS003G020082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F02AtanDown ^ 2) 4 q11EdgeS003G020082F02AtanP4 q11EdgeS003G020082F02AtanP5 q11EdgeS003G020082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0b7b0e98c18eee1f : q11EdgeS003G020082F02AtanP6 = N3.frac (3304106105529567337057312696028339130223373631547182322251621657792110342606230935985738665892331922800673114127743105712890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G020082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F02AtanP6_exact : (q11EdgeS003G020082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G020082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G020082F02AtanP6 = N3.frac (3304106105529567337057312696028339130223373631547182322251621657792110342606230935985738665892331922800673114127743105712890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0b7b0e98c18eee1f
  have hBridge2 : q11EdgeS003G020082F02AtanP5 = N3.frac (2707353639971351730097994284137967132772302435369466823170102587836513070739962011316149391626814462890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f48f8f7d42d40576
  have hBridge3 : q11EdgeS003G020082F02AtanDown = N3.frac (34934497345) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34934497345 : Int) * (34934497345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1220419104747812049025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F02AtanDown ^ 2) = (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanDown) := pow_two q11EdgeS003G020082F02AtanDown
  have hBridge10 : (q11EdgeS003G020082F02AtanDown ^ 2) = N3.frac (1220419104747812049025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2707353639971351730097994284137967132772302435369466823170102587836513070739962011316149391626814462890625 : Int) * (1220419104747812049025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3304106105529567337057312696028339130223373631547182322251621657792110342606230935985738665892331922800673114127743105712890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F02AtanP5 * (q11EdgeS003G020082F02AtanDown ^ 2)) = N3.frac (3304106105529567337057312696028339130223373631547182322251621657792110342606230935985738665892331922800673114127743105712890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3304106105529567337057312696028339130223373631547182322251621657792110342606230935985738665892331922800673114127743105712890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3304106105529567337057312696028339130223373631547182322251621657792110342606230935985738665892331922800673114127743105712890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F02AtanP5 * (q11EdgeS003G020082F02AtanDown ^ 2)) = q11EdgeS003G020082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F02AtanDown ^ 2) 5 q11EdgeS003G020082F02AtanP5 q11EdgeS003G020082F02AtanP6 q11EdgeS003G020082F02AtanP5_exact hBridge19
def q11EdgeS003G020082F02AtanSeries : QI := ⟨((21776738056705035374629989326629981914007948403530642435408752868282982094398874969937795373668301177197788766456218674588697137734870760305214764512424705 : Rat) / (819 * 2 ^ 507)), ((21776738057017148558935404224580009556064869058718719892345886493580843963181317026472697697522538539075618706456212453784995802081999462973315648993119487 : Rat) / (819 * 2 ^ 507))⟩
def q11EdgeS003G020082F02AtanShifted : QI := ⟨((21776738056705035374629989326629981914007948403530642435408752868282982094398874969937795373668301177197788766456218674588697137734870760305214764512424705 : Rat) / (819 * 2 ^ 507)), ((21776738057017148558935404224580009556064869058718719892345886493580843963181317026472697697522538539075618706456212453784995802081999462973315648993119487 : Rat) / (819 * 2 ^ 507))⟩
def q11EdgeS003G020082F02AtanPositive : QI := ⟨((49328954556713958912977656644154998604663686238381362221487804102453758134636351288679326212956023112650415781926519698900601866763630106939073852951753021099195822381361 : Rat) / (78105926513671875 * 2 ^ 507)), ((49328954556743724345909670663070639375064976575627039390196892305898410187404868216401892036947580384280268533810364046111343618310435544931960606193462355436700464965327 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS003G020082F02AtanValue : QI := ⟨((1657333648611 : Rat) / 1099511627776), ((1657333648613 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6fa15ab4a62614cb : q11EdgeS003G020082F02AtanSeries.lo = N3.frac (21776738056705035374629989326629981914007948403530642435408752868282982094398874969937795373668301177197788766456218674588697137734870760305214764512424705) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b78c03f20c865638 : q11EdgeS003G020082F02AtanSeries.hi = N3.frac (21776738057017148558935404224580009556064869058718719892345886493580843963181317026472697697522538539075618706456212453784995802081999462973315648993119487) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F02AtanSeries_exact : atser q11EdgeS003G020082F02AtanRatio = q11EdgeS003G020082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G020082F02AtanRatio q11EdgeS003G020082F02AtanDown q11EdgeS003G020082F02AtanUp q11EdgeS003G020082F02AtanH0 q11EdgeS003G020082F02AtanP6 q11EdgeS003G020082F02AtanSeries
    q11EdgeS003G020082F02AtanDown_exact q11EdgeS003G020082F02AtanUp_exact q11EdgeS003G020082F02AtanH0_exact q11EdgeS003G020082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F02AtanDown = N3.frac (34934497345) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G020082F02AtanUp = N3.frac (69868994691) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G020082F02AtanH0 = N3.frac (158655566574821467217287296875741149840524418342130295334771324375364373110275037421822153511591791543276413303447423587) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_237febc3c1a77492
  have hBridge7 : q11EdgeS003G020082F02AtanP6 = N3.frac (3304106105529567337057312696028339130223373631547182322251621657792110342606230935985738665892331922800673114127743105712890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0b7b0e98c18eee1f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (34934497345 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34934497345 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G020082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (34934497345 : Int) * (158655566574821467217287296875741149840524418342130295334771324375364373110275037421822153511591791543276413303447423587 : Int) * (((63 * 2 ^ 429 : Nat) : Int) : Int) = (5542552469277571290351327610807805994011047465980820104016634717573300475828492687032421666912885868392383313150406698647141876515 : Int) * 549755813888 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanH0) = N3.frac (5542552469277571290351327610807805994011047465980820104016634717573300475828492687032421666912885868392383313150406698647141876515) (((63 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34934497345 : Int) * (3304106105529567337057312696028339130223373631547182322251621657792110342606230935985738665892331922800673114127743105712890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (115427285971220959955427410492236805389548055388228049078930211226082977325724415013650652381479511612938859869708523517369031871337890625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanP6) = N3.frac (115427285971220959955427410492236805389548055388228049078930211226082977325724415013650652381479511612938859869708523517369031871337890625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (115427285971220959955427410492236805389548055388228049078930211226082977325724415013650652381479511612938859869708523517369031871337890625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (115427285971220959955427410492236805389548055388228049078930211226082977325724415013650652381479511612938859869708523517369031871337890625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanP6) / (13 : Rat)) = N3.frac (115427285971220959955427410492236805389548055388228049078930211226082977325724415013650652381479511612938859869708523517369031871337890625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((5542552469277571290351327610807805994011047465980820104016634717573300475828492687032421666912885868392383313150406698647141876515 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (115427285971220959955427410492236805389548055388228049078930211226082977325724415013650652381479511612938859869708523517369031871337890625 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (21776738056705035374629989326629981914007948403530642435408752868282982094398874969937795373668301177197788766456218674588697137734870760305214764512424705 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanH0) - ((q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanP6) / (13 : Rat))) = N3.frac (21776738056705035374629989326629981914007948403530642435408752868282982094398874969937795373668301177197788766456218674588697137734870760305214764512424705) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((5542552469277571290351327610807805994011047465980820104016634717573300475828492687032421666912885868392383313150406698647141876515 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (115427285971220959955427410492236805389548055388228049078930211226082977325724415013650652381479511612938859869708523517369031871337890625 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (21776738056705049918468021700470936297861670425368121518463731785017166039605489456392938414944592897179988832874681904885040721008833948803230553086643455 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanH0) + ((q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanP6) / (13 : Rat))) = N3.frac (21776738056705049918468021700470936297861670425368121518463731785017166039605489456392938414944592897179988832874681904885040721008833948803230553086643455) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((69868994691 : Int) * 549755813888 - (34934497345 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G020082F02AtanUp - q11EdgeS003G020082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((21776738056705049918468021700470936297861670425368121518463731785017166039605489456392938414944592897179988832874681904885040721008833948803230553086643455 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 507 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (21776738057017148558935404224580009556064869058718719892345886493580843963181317026472697697522538539075618706456212453784995802081999462973315648993119487 : Int) * ((819 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanH0) + ((q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G020082F02AtanUp - q11EdgeS003G020082F02AtanDown)) = N3.frac (21776738057017148558935404224580009556064869058718719892345886493580843963181317026472697697522538539075618706456212453784995802081999462973315648993119487) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G020082F02AtanSeries.lo = N3.frac (21776738056705035374629989326629981914007948403530642435408752868282982094398874969937795373668301177197788766456218674588697137734870760305214764512424705) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6fa15ab4a62614cb
  have hBridge52 : q11EdgeS003G020082F02AtanSeries.hi = N3.frac (21776738057017148558935404224580009556064869058718719892345886493580843963181317026472697697522538539075618706456212453784995802081999462973315648993119487) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b78c03f20c865638
  have hInt53 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (21776738056705035374629989326629981914007948403530642435408752868282982094398874969937795373668301177197788766456218674588697137734870760305214764512424705 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (21776738056705035374629989326629981914007948403530642435408752868282982094398874969937795373668301177197788766456218674588697137734870760305214764512424705 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanH0) - ((q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanP6) / (13 : Rat))) = q11EdgeS003G020082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (21776738057017148558935404224580009556064869058718719892345886493580843963181317026472697697522538539075618706456212453784995802081999462973315648993119487 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (21776738057017148558935404224580009556064869058718719892345886493580843963181317026472697697522538539075618706456212453784995802081999462973315648993119487 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanH0) + ((q11EdgeS003G020082F02AtanDown * q11EdgeS003G020082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G020082F02AtanUp - q11EdgeS003G020082F02AtanDown)) = q11EdgeS003G020082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cd152ae379e5df27 : q11EdgeS003G020082F02AtanShifted.lo = N3.frac (21776738056705035374629989326629981914007948403530642435408752868282982094398874969937795373668301177197788766456218674588697137734870760305214764512424705) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5394b588cf507768 : q11EdgeS003G020082F02AtanShifted.hi = N3.frac (21776738057017148558935404224580009556064869058718719892345886493580843963181317026472697697522538539075618706456212453784995802081999462973315648993119487) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F02AtanShifted_exact : atanS q11EdgeS003G020082F02AtanReduced = q11EdgeS003G020082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G020082F02AtanReduced q11EdgeS003G020082F02AtanRatio q11EdgeS003G020082F02AtanIndex q11EdgeS003G020082F02AtanSeries q11EdgeS003G020082F02AtanShifted
    q11EdgeS003G020082F02AtanIndex_exact q11EdgeS003G020082F02AtanRatio_exact q11EdgeS003G020082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F02AtanSeries.lo = N3.frac (21776738056705035374629989326629981914007948403530642435408752868282982094398874969937795373668301177197788766456218674588697137734870760305214764512424705) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6fa15ab4a62614cb
  have hBridge5 : q11EdgeS003G020082F02AtanSeries.hi = N3.frac (21776738057017148558935404224580009556064869058718719892345886493580843963181317026472697697522538539075618706456212453784995802081999462973315648993119487) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b78c03f20c865638
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (21776738056705035374629989326629981914007948403530642435408752868282982094398874969937795373668301177197788766456218674588697137734870760305214764512424705 : Int) * 1) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (21776738056705035374629989326629981914007948403530642435408752868282982094398874969937795373668301177197788766456218674588697137734870760305214764512424705 : Int) * 1 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G020082F02AtanSeries.lo) = N3.frac (21776738056705035374629989326629981914007948403530642435408752868282982094398874969937795373668301177197788766456218674588697137734870760305214764512424705) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (21776738057017148558935404224580009556064869058718719892345886493580843963181317026472697697522538539075618706456212453784995802081999462973315648993119487 : Int) * 1) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (21776738057017148558935404224580009556064869058718719892345886493580843963181317026472697697522538539075618706456212453784995802081999462973315648993119487 : Int) * 1 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G020082F02AtanSeries.hi) = N3.frac (21776738057017148558935404224580009556064869058718719892345886493580843963181317026472697697522538539075618706456212453784995802081999462973315648993119487) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G020082F02AtanShifted.lo = N3.frac (21776738056705035374629989326629981914007948403530642435408752868282982094398874969937795373668301177197788766456218674588697137734870760305214764512424705) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd152ae379e5df27
  have hBridge17 : q11EdgeS003G020082F02AtanShifted.hi = N3.frac (21776738057017148558935404224580009556064869058718719892345886493580843963181317026472697697522538539075618706456212453784995802081999462973315648993119487) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5394b588cf507768
  have hInt18 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (21776738056705035374629989326629981914007948403530642435408752868282982094398874969937795373668301177197788766456218674588697137734870760305214764512424705 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (21776738056705035374629989326629981914007948403530642435408752868282982094398874969937795373668301177197788766456218674588697137734870760305214764512424705 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G020082F02AtanSeries.lo) = q11EdgeS003G020082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (21776738057017148558935404224580009556064869058718719892345886493580843963181317026472697697522538539075618706456212453784995802081999462973315648993119487 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (21776738057017148558935404224580009556064869058718719892345886493580843963181317026472697697522538539075618706456212453784995802081999462973315648993119487 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G020082F02AtanSeries.hi) = q11EdgeS003G020082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G020082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d9b5974bff210d0e : q11EdgeS003G020082F02AtanPositive.lo = N3.frac (49328954556713958912977656644154998604663686238381362221487804102453758134636351288679326212956023112650415781926519698900601866763630106939073852951753021099195822381361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c651fe3e7e0c9cd6 : q11EdgeS003G020082F02AtanPositive.hi = N3.frac (49328954556743724345909670663070639375064976575627039390196892305898410187404868216401892036947580384280268533810364046111343618310435544931960606193462355436700464965327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F02AtanPositive_exact : atanP q11EdgeS003G020082F02AtanMagnitude = q11EdgeS003G020082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G020082F02AtanMagnitude q11EdgeS003G020082F02AtanReduced q11EdgeS003G020082F02AtanShifted q11EdgeS003G020082F02AtanPositive
    q11EdgeS003G020082F02AtanReduced_exact q11EdgeS003G020082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F02AtanMagnitude = N3.frac (6188434593593181759269) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (1 : Int) * 393247049725000000000 < (6188434593593181759269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5795187543868181759268 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G020082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G020082F02AtanShifted.lo = N3.frac (21776738056705035374629989326629981914007948403530642435408752868282982094398874969937795373668301177197788766456218674588697137734870760305214764512424705) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd152ae379e5df27
  have hBridge24 : q11EdgeS003G020082F02AtanShifted.hi = N3.frac (21776738057017148558935404224580009556064869058718719892345886493580843963181317026472697697522538539075618706456212453784995802081999462973315648993119487) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5394b588cf507768
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 507 : Nat) : Int) - (21776738057017148558935404224580009556064869058718719892345886493580843963181317026472697697522538539075618706456212453784995802081999462973315648993119487 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (49328954556713958912977656644154998604663686238381362221487804102453758134636351288679326212956023112650415781926519698900601866763630106939073852951753021099195822381361 : Int) * 100000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082F02AtanShifted.hi) = N3.frac (49328954556713958912977656644154998604663686238381362221487804102453758134636351288679326212956023112650415781926519698900601866763630106939073852951753021099195822381361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 507 : Nat) : Int) - (21776738056705035374629989326629981914007948403530642435408752868282982094398874969937795373668301177197788766456218674588697137734870760305214764512424705 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (49328954556743724345909670663070639375064976575627039390196892305898410187404868216401892036947580384280268533810364046111343618310435544931960606193462355436700464965327 : Int) * 200000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082F02AtanShifted.lo) = N3.frac (49328954556743724345909670663070639375064976575627039390196892305898410187404868216401892036947580384280268533810364046111343618310435544931960606193462355436700464965327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G020082F02AtanPositive.lo = N3.frac (49328954556713958912977656644154998604663686238381362221487804102453758134636351288679326212956023112650415781926519698900601866763630106939073852951753021099195822381361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d9b5974bff210d0e
  have hBridge46 : q11EdgeS003G020082F02AtanPositive.hi = N3.frac (49328954556743724345909670663070639375064976575627039390196892305898410187404868216401892036947580384280268533810364046111343618310435544931960606193462355436700464965327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c651fe3e7e0c9cd6
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (49328954556713958912977656644154998604663686238381362221487804102453758134636351288679326212956023112650415781926519698900601866763630106939073852951753021099195822381361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (49328954556713958912977656644154998604663686238381362221487804102453758134636351288679326212956023112650415781926519698900601866763630106939073852951753021099195822381361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082F02AtanShifted.hi) = q11EdgeS003G020082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (49328954556743724345909670663070639375064976575627039390196892305898410187404868216401892036947580384280268533810364046111343618310435544931960606193462355436700464965327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (49328954556743724345909670663070639375064976575627039390196892305898410187404868216401892036947580384280268533810364046111343618310435544931960606193462355436700464965327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082F02AtanShifted.lo) = q11EdgeS003G020082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G020082F02AtanValue_exact : atanI q11EdgeS003G020082F02AtanArgument = q11EdgeS003G020082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G020082F02AtanArgument q11EdgeS003G020082F02AtanMagnitude q11EdgeS003G020082F02AtanPositive q11EdgeS003G020082F02AtanValue
    q11EdgeS003G020082F02AtanMagnitude_exact q11EdgeS003G020082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F02AtanArgument = N3.frac (6188434593593181759269) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (0 : Int) * 393247049725000000000 ≤ (6188434593593181759269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6188434593593181759269 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G020082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082F02AtanPositive.lo = N3.frac (49328954556713958912977656644154998604663686238381362221487804102453758134636351288679326212956023112650415781926519698900601866763630106939073852951753021099195822381361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d9b5974bff210d0e
  have hBridge10 : q11EdgeS003G020082F02AtanPositive.hi = N3.frac (49328954556743724345909670663070639375064976575627039390196892305898410187404868216401892036947580384280268533810364046111343618310435544931960606193462355436700464965327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c651fe3e7e0c9cd6
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1657333648611 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (49328954556713958912977656644154998604663686238381362221487804102453758134636351288679326212956023112650415781926519698900601866763630106939073852951753021099195822381361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28226490742660166867258297771335474455485983372005231657934782857291373035359038032321506162090547543929391042659770688177271273494204262203492298507271431109205752283136 rfl
  have hInt13 : (49328954556713958912977656644154998604663686238381362221487804102453758134636351288679326212956023112650415781926519698900601866763630106939073852951753021099195822381361 : Int) * 1099511627776 < ((1657333648611 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4499423660012442892761262308032246560937720677180193910751931381853323977036328916523686777544651488133306641672159220960288945146910690319408874535928568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS003G020082F02AtanPositive.lo) = N3.frac (1657333648611) 1099511627776 := root129_rdn_cert (1657333648611 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1657333648613 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (49328954556743724345909670663070639375064976575627039390196892305898410187404868216401892036947580384280268533810364046111343618310435544931960606193462355436700464965327 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28228015954523647387226575581961172874836783509548349263436897479598570548612560747740162633324132290865442036626629334633124035180637675700066099547211564562749170122751 rfl
  have hInt17 : (49328954556743724345909670663070639375064976575627039390196892305898410187404868216401892036947580384280268533810364046111343618310435544931960606193462355436700464965327 : Int) * 1099511627776 ≤ (1657333648613 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4497898448148962372792984497406548141586920539637076305249816759546126463782806201105030306311066741197255647705300574504436183460477276822835073495988435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS003G020082F02AtanPositive.hi) = N3.frac (1657333648613) 1099511627776 := root129_rup_cert (1657333648613 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G020082F02AtanValue.lo = N3.frac (1657333648611) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G020082F02AtanValue.hi = N3.frac (1657333648613) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1657333648611 : Int) * 1099511627776 = (1657333648611 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G020082F02AtanPositive.lo) = q11EdgeS003G020082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1657333648613 : Int) * 1099511627776 = (1657333648613 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G020082F02AtanPositive.hi) = q11EdgeS003G020082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G020082F02 : EV := ⟨⟨((1812844736367 : Rat) / 549755813888), ((3625689472935 : Rat) / 1099511627776)⟩, ⟨((1740369112185 : Rat) / 1099511627776), ((870184556113 : Rat) / 549755813888)⟩, ⟨((1657333648611 : Rat) / 1099511627776), ((1657333648613 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G020082F02AtU_exact : edge q11EdgeS003G020082F02U q11EdgeS003G020082Y = q11EdgeS003G020082F02 := by
  refine q11Edge082_exact q11EdgeS003G020082F02U q11EdgeS003G020082Y q11EdgeS003G020082F02LogArgument q11EdgeS003G020082F02AtanArgument q11EdgeS003G020082F02LogValue q11EdgeS003G020082F02AtanValue q11EdgeS003G020082F02
    q11EdgeS003G020082F02LogArgument_exact q11EdgeS003G020082F02AtanArgument_exact q11EdgeS003G020082F02LogValue_exact q11EdgeS003G020082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F02U = N3.frac (6188434593593181759269) (1273591196524462405000) := rfl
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
  have hInt18 : (0 : Int) * 1273591196524462405000 ≤ (6188434593593181759269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6188434593593181759269 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G020082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254718239304892481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254718239304892480 rfl
  have hInt22 : (0 : Int) * 254718239304892481 ≤ (78649409945000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78649409945000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G020082F02LogValue.lo = N3.frac (1740369112185) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G020082F02LogValue.hi = N3.frac (870184556113) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1740369112185 : Int) * (1099511627776 : Int) = (1740369112185 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F02LogValue.lo) = N3.frac (1740369112185) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (870184556113 : Int) * (549755813888 : Int) = (870184556113 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F02LogValue.hi) = N3.frac (870184556113) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G020082F02AtanValue.lo = N3.frac (1657333648611) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G020082F02AtanValue.hi = N3.frac (1657333648613) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1740369112185 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (640857484409 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F02LogValue.lo) - (1 : Rat)) = N3.frac (640857484409) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1400328329611795172724865761280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6188434593593181759269 : Int) * (640857484409 : Int) * (1400328329611795172724865761280000 : Int) = (3965904626079758730579436358737021 : Int) * 1273591196524462405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F02LogValue.lo) - (1 : Rat))) = N3.frac (3965904626079758730579436358737021) (1400328329611795172724865761280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (78649409945000000 : Int) * (1657333648611 : Int) * (4376026030036859914765205504 : Int) = (2036692399144517481818671875 : Int) * 254718239304892481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G020082Y * q11EdgeS003G020082F02AtanValue.lo) = N3.frac (2036692399144517481818671875) (4376026030036859914765205504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1400328329611795172724865761280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1400328329611795172724865761280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3965904626079758730579436358737021 : Int) * 4376026030036859914765205504 + (2036692399144517481818671875 : Int) * 1400328329611795172724865761280000) * (1400328329611795172724865761280000 : Int) = (4617646193806004324761411358737021 : Int) * 1400328329611795172724865761280000 * 4376026030036859914765205504 := rfl
  have hBridge57 : ((q11EdgeS003G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F02AtanValue.lo)) = N3.frac (4617646193806004324761411358737021) (1400328329611795172724865761280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((870184556113 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (320428742225 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F02LogValue.hi) - (1 : Rat)) = N3.frac (320428742225) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (28006566592235903454497315225600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6188434593593181759269 : Int) * (320428742225 : Int) * (28006566592235903454497315225600 : Int) = (79318092526669690978335136217341 : Int) * 1273591196524462405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F02LogValue.hi) - (1 : Rat))) = N3.frac (79318092526669690978335136217341) (28006566592235903454497315225600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (78649409945000000 : Int) * (1657333648613 : Int) * (4376026030036859914765205504 : Int) = (2036692399146975275879453125 : Int) * 254718239304892481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G020082Y * q11EdgeS003G020082F02AtanValue.hi) = N3.frac (2036692399146975275879453125) (4376026030036859914765205504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (28006566592235903454497315225600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (28006566592235903454497315225600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((79318092526669690978335136217341 : Int) * 4376026030036859914765205504 + (2036692399146975275879453125 : Int) * 28006566592235903454497315225600) * (28006566592235903454497315225600 : Int) = (92352923881210332743963636217341 : Int) * 28006566592235903454497315225600 * 4376026030036859914765205504 := rfl
  have hBridge77 : ((q11EdgeS003G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F02AtanValue.hi)) = N3.frac (92352923881210332743963636217341) (28006566592235903454497315225600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1400328329611795172724865761280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3625689472734 : Int) * 1400328329611795172724865761280000 ≤ (4617646193806004324761411358737021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 617985176890145809865126283575296 rfl
  have hInt80 : (4617646193806004324761411358737021 : Int) * 1099511627776 < ((3625689472734 : Int)+1) * 1400328329611795172724865761280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782343152721649362859739477704703 rfl
  have hBridge81 : (rdn ((q11EdgeS003G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F02AtanValue.lo))) = N3.frac (3625689472734) 1099511627776 := root129_rdn_cert (3625689472734 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (28006566592235903454497315225600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3625689472935 : Int)-1) * 28006566592235903454497315225600 < (92352923881210332743963636217341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7831323818369603256792924553215 rfl
  have hInt84 : (92352923881210332743963636217341 : Int) * 1099511627776 ≤ (3625689472935 : Int) * 28006566592235903454497315225600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20175242773866300197704390672384 rfl
  have hBridge85 : (rup ((q11EdgeS003G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F02AtanValue.hi))) = N3.frac (3625689472935) 1099511627776 := root129_rup_cert (3625689472935 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G020082F02.g.lo = N3.frac (1812844736367) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3625689472734 : Int) * 549755813888 = (1812844736367 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F02AtanValue.lo))) = q11EdgeS003G020082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G020082F02.g.hi = N3.frac (3625689472935) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3625689472935 : Int) * 1099511627776 = (3625689472935 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F02AtanValue.hi))) = q11EdgeS003G020082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G020082F02.l.lo = N3.frac (1740369112185) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1740369112185 : Int) * 1099511627776 = (1740369112185 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F02LogValue.lo) = q11EdgeS003G020082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G020082F02.l.hi = N3.frac (870184556113) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (870184556113 : Int) * 549755813888 = (870184556113 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F02LogValue.hi) = q11EdgeS003G020082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G020082F02.a.lo = N3.frac (1657333648611) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1657333648611 : Int) * 1099511627776 = (1657333648611 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G020082F02AtanValue.lo = q11EdgeS003G020082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G020082F02.a.hi = N3.frac (1657333648613) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1657333648613 : Int) * 1099511627776 = (1657333648613 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G020082F02AtanValue.hi = q11EdgeS003G020082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G020082F02_exact : edge (q11EdgeS003G020082X + frequencyEdge 2) q11EdgeS003G020082Y = q11EdgeS003G020082F02 := by
  rw [q11EdgeS003G020082F02U_exact]
  exact q11EdgeS003G020082F02AtU_exact

end Li2Lean.P0.Q11Data
end
