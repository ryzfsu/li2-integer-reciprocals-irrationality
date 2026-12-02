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
def q11EdgeS003G020082F03U : Rat := ((7462025790117644164269 : Rat) / 1273591196524462405000)
def q11EdgeS003G020082F03LogArgument : Rat := ((55836472134498268298226014144406551456304361 : Rat) / 1622034535864611819557033574258384025000000)
def q11EdgeS003G020082F03AtanArgument : Rat := ((7462025790117644164269 : Rat) / 393247049725000000000)
theorem q11EdgeS003G020082F03U_exact : q11EdgeS003G020082X + frequencyEdge 3 = q11EdgeS003G020082F03U := by
  have hBridge1 : q11EdgeS003G020082X = N3.frac (3004456602282025746769) (1273591196524462405000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004456602282025746769 : Int) * 2 + (7 : Int) * 1273591196524462405000) * (1273591196524462405000 : Int) = (7462025790117644164269 : Int) * 1273591196524462405000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G020082X + frequencyEdge 3) = N3.frac (7462025790117644164269) (1273591196524462405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G020082F03U = N3.frac (7462025790117644164269) (1273591196524462405000) := rfl
  have hInt9 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7462025790117644164269 : Int) * 1273591196524462405000 = (7462025790117644164269 : Int) * 1273591196524462405000 := rfl
  have hBridge12 : (q11EdgeS003G020082X + frequencyEdge 3) = q11EdgeS003G020082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G020082F03LogArgument_exact : q11EdgeS003G020082F03U ^ 2 + q11EdgeS003G020082Y ^ 2 = q11EdgeS003G020082F03LogArgument := by
  have hBridge1 : q11EdgeS003G020082F03U = N3.frac (7462025790117644164269) (1273591196524462405000) := rfl
  have hInt2 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7462025790117644164269 : Int) * (7462025790117644164269 : Int) * (1622034535864611819557033574258384025000000 : Int) = (55681828892380851675650389144406551456304361 : Int) * 1273591196524462405000 * 1273591196524462405000 := rfl
  have hBridge6 : (q11EdgeS003G020082F03U * q11EdgeS003G020082F03U) = N3.frac (55681828892380851675650389144406551456304361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F03U ^ 2) = (q11EdgeS003G020082F03U * q11EdgeS003G020082F03U) := pow_two q11EdgeS003G020082F03U
  have hBridge8 : (q11EdgeS003G020082F03U ^ 2) = N3.frac (55681828892380851675650389144406551456304361) (1622034535864611819557033574258384025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((55681828892380851675650389144406551456304361 : Int) * 64881381434584472782281342970335361 + (6185729684696664903025000000000000 : Int) * 1622034535864611819557033574258384025000000) * (1622034535864611819557033574258384025000000 : Int) = (55836472134498268298226014144406551456304361 : Int) * 1622034535864611819557033574258384025000000 * 64881381434584472782281342970335361 := rfl
  have hBridge21 : ((q11EdgeS003G020082F03U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = N3.frac (55836472134498268298226014144406551456304361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G020082F03LogArgument = N3.frac (55836472134498268298226014144406551456304361) (1622034535864611819557033574258384025000000) := rfl
  have hInt23 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55836472134498268298226014144406551456304361 : Int) * 1622034535864611819557033574258384025000000 = (55836472134498268298226014144406551456304361 : Int) * 1622034535864611819557033574258384025000000 := rfl
  have hBridge26 : ((q11EdgeS003G020082F03U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = q11EdgeS003G020082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G020082F03AtanArgument_exact : q11EdgeS003G020082F03U / q11EdgeS003G020082Y = q11EdgeS003G020082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G020082F03U = N3.frac (7462025790117644164269) (1273591196524462405000) := rfl
  have hBridge2 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78649409945000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7462025790117644164269 : Int) * 254718239304892481 * (393247049725000000000 : Int) = (7462025790117644164269 : Int) * 1273591196524462405000 * (78649409945000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G020082F03U / q11EdgeS003G020082Y) = N3.frac (7462025790117644164269) (393247049725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G020082F03AtanArgument = N3.frac (7462025790117644164269) (393247049725000000000) := rfl
  have hInt10 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7462025790117644164269 : Int) * 393247049725000000000 = (7462025790117644164269 : Int) * 393247049725000000000 := rfl
  have hBridge13 : (q11EdgeS003G020082F03U / q11EdgeS003G020082Y) = q11EdgeS003G020082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G020082F03LogK : Int := 5
def q11EdgeS003G020082F03LogDown : Rat := ((1182790212855 : Rat) / 1099511627776)
def q11EdgeS003G020082F03LogUp : Rat := ((147848776607 : Rat) / 137438953472)
def q11EdgeS003G020082F03LogY : Rat := ((83278585079 : Rat) / 2282301840631)
theorem q11EdgeS003G020082F03LogK_exact : logRed q11EdgeS003G020082F03LogArgument = q11EdgeS003G020082F03LogK := by
  have hBridge1 : q11EdgeS003G020082F03LogArgument = N3.frac (55836472134498268298226014144406551456304361) (1622034535864611819557033574258384025000000) := rfl
  have hInt2 : (1622034535864611819557033574258384025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-743290931454041736902492470982477797590759 : Int) * 55836472134498268298226014144406551456304361 + (25586843229473025227774313168259328487289105 : Int) * 1622034535864611819557033574258384025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G020082F03LogArgument.num = (55836472134498268298226014144406551456304361 : Int) ∧ q11EdgeS003G020082F03LogArgument.den = (1622034535864611819557033574258384025000000 : Nat) := N3.canonical hInt2 (-743290931454041736902492470982477797590759) (25586843229473025227774313168259328487289105) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 55836472134498268298226014144406551456304361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (55836472134498268298226014144406551456304361 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 55836472134498268298226014144406551456304361 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1622034535864611819557033574258384025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1622034535864611819557033574258384025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1622034535864611819557033574258384025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51905105147667578225825074376268288800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55836472134498268298226014144406551456304361 : Int) * 1 * (51905105147667578225825074376268288800000000 : Int) = (55836472134498268298226014144406551456304361 : Int) * 1622034535864611819557033574258384025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G020082F03LogArgument / pow2z (5 : Int)) = N3.frac (55836472134498268298226014144406551456304361) (51905105147667578225825074376268288800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (51905105147667578225825074376268288800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51905105147667578225825074376268288799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (55836472134498268298226014144406551456304361 : Int) * 3 ≤ (4 : Int) * 51905105147667578225825074376268288800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40111004187175508008622255071853500831086917 rfl
  have hBridge42 : (q11EdgeS003G020082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (51905105147667578225825074376268288800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51905105147667578225825074376268288799999999 rfl
  have hInt45 : (2 : Int) * 51905105147667578225825074376268288800000000 ≤ (55836472134498268298226014144406551456304361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63699206108159648443027893680683076768913083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G020082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G020082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G020082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 55836472134498268298226014144406551456304361 : Int) - (Nat.log2 1622034535864611819557033574258384025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G020082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G020082F03LogDown_exact : rdn (q11EdgeS003G020082F03LogArgument / pow2z q11EdgeS003G020082F03LogK) = q11EdgeS003G020082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G020082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G020082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F03LogArgument = N3.frac (55836472134498268298226014144406551456304361) (1622034535864611819557033574258384025000000) := rfl
  have hInt10 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51905105147667578225825074376268288800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55836472134498268298226014144406551456304361 : Int) * 1 * (51905105147667578225825074376268288800000000 : Int) = (55836472134498268298226014144406551456304361 : Int) * 1622034535864611819557033574258384025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F03LogArgument / pow2z q11EdgeS003G020082F03LogK) = N3.frac (55836472134498268298226014144406551456304361) (51905105147667578225825074376268288800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51905105147667578225825074376268288800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1182790212855 : Int) * 51905105147667578225825074376268288800000000 ≤ (55836472134498268298226014144406551456304361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 565125129659245562271646901298776397531136 rfl
  have hInt18 : (55836472134498268298226014144406551456304361 : Int) * 1099511627776 < ((1182790212855 : Int)+1) * 51905105147667578225825074376268288800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51339980018008332663553427474969512402468863 rfl
  have hBridge19 : (rdn (q11EdgeS003G020082F03LogArgument / pow2z q11EdgeS003G020082F03LogK)) = N3.frac (1182790212855) 1099511627776 := root129_rdn_cert (1182790212855 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082F03LogDown = N3.frac (1182790212855) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1182790212855 : Int) * 1099511627776 = (1182790212855 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G020082F03LogArgument / pow2z q11EdgeS003G020082F03LogK)) = q11EdgeS003G020082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082F03LogUp_exact : rup (q11EdgeS003G020082F03LogArgument / pow2z q11EdgeS003G020082F03LogK) = q11EdgeS003G020082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G020082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G020082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F03LogArgument = N3.frac (55836472134498268298226014144406551456304361) (1622034535864611819557033574258384025000000) := rfl
  have hInt10 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51905105147667578225825074376268288800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55836472134498268298226014144406551456304361 : Int) * 1 * (51905105147667578225825074376268288800000000 : Int) = (55836472134498268298226014144406551456304361 : Int) * 1622034535864611819557033574258384025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F03LogArgument / pow2z q11EdgeS003G020082F03LogK) = N3.frac (55836472134498268298226014144406551456304361) (51905105147667578225825074376268288800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51905105147667578225825074376268288800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1182790212856 : Int)-1) * 51905105147667578225825074376268288800000000 < (55836472134498268298226014144406551456304361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 565125129659245562271646901298776397531135 rfl
  have hInt18 : (55836472134498268298226014144406551456304361 : Int) * 1099511627776 ≤ (1182790212856 : Int) * 51905105147667578225825074376268288800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51339980018008332663553427474969512402468864 rfl
  have hBridge19 : (rup (q11EdgeS003G020082F03LogArgument / pow2z q11EdgeS003G020082F03LogK)) = N3.frac (1182790212856) 1099511627776 := root129_rup_cert (1182790212856 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082F03LogUp = N3.frac (147848776607) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1182790212856 : Int) * 137438953472 = (147848776607 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G020082F03LogArgument / pow2z q11EdgeS003G020082F03LogK)) = q11EdgeS003G020082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082F03LogY_exact : logCoordinate q11EdgeS003G020082F03LogDown = q11EdgeS003G020082F03LogY := by
  have hBridge1 : q11EdgeS003G020082F03LogDown = N3.frac (1182790212855) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1182790212855 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (83278585079 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G020082F03LogDown - (1 : Rat)) = N3.frac (83278585079) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1182790212855 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2282301840631 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G020082F03LogDown + (1 : Rat)) = N3.frac (2282301840631) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83278585079 : Int) * 1099511627776 * (2282301840631 : Int) = (83278585079 : Int) * 1099511627776 * (2282301840631 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G020082F03LogDown - (1 : Rat)) / (q11EdgeS003G020082F03LogDown + (1 : Rat))) = N3.frac (83278585079) (2282301840631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G020082F03LogDown = ((q11EdgeS003G020082F03LogDown - (1 : Rat)) / (q11EdgeS003G020082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G020082F03LogDown = N3.frac (83278585079) (2282301840631) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G020082F03LogY = N3.frac (83278585079) (2282301840631) := rfl
  have hInt23 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83278585079 : Int) * 2282301840631 = (83278585079 : Int) * 2282301840631 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G020082F03LogDown = q11EdgeS003G020082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G020082F03LogH0 : Rat := ((13293119243378826661555067652172339045553690297864850347263988163891117558100063919807870435662101636330245733086095456111276588 : Rat) / 13287217498432796044270480714133848493918610203066978244795922059965807087609553579466126558962671137187329116402070934867565465)
def q11EdgeS003G020082F03LogH1 : Rat := ((850969042601675332885260121467275894014867144891281545919434077324143930652125059578136159965233066403 : Rat) / 2550867396764935163432069949310392527831322376665062681143938369693696523191642182021976377574694885065)
def q11EdgeS003G020082F03LogH2 : Rat := ((98035862626156753387565869308467151013464699412059943770382608487869123711328 : Rat) / 489713100327122474024072871503699453402434706669248456410039837347231954428665)
def q11EdgeS003G020082F03LogH3 : Rat := ((2688917713715343490326584378788435334962523094810959 : Rat) / 18802931186164034186867921555556741804823004305751253)
def q11EdgeS003G020082F03LogH4 : Rat := ((57360336513818997920185940 : Rat) / 515681267483017401725337939)
def q11EdgeS003G020082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082F03LogP1 : Rat := ((6935322732760241436241 : Rat) / 5208901691747650522478161)
def q11EdgeS003G020082F03LogP2 : Rat := ((48098701407540983253719038902201778468210081 : Rat) / 27132656834291535623186033990702369126728721941921)
def q11EdgeS003G020082F03LogP3 : Rat := ((333580017287966003220544939416509010501101546110717832939954945521 : Rat) / 141331342085749631752979183695151357403300059644804749324686821745232887281)
def q11EdgeS003G020082F03LogP4 : Rat := ((2313485077091784963622931411736845272831807406431682766154045737645375330668715950026561 : Rat) / 736181066887427175593670981041960325492445130350667440445581059074659891252999186730729113297170241)
def q11EdgeS003G020082F03LogP5 : Rat := ((16044765647056235926400288504422419937858628893027657253014317345047119160899086912389279415900109516737997201 : Rat) / 3834694804742509680886141620240648915993826898432028353476456582962714888199005362039286164202791092983356166349804021606801)
def q11EdgeS003G020082F03LogP6 : Rat := ((111275627933839697582387290290460990027159838777885185651185236705534258472630982860238454569332023692757523307041760553386077961441 : Rat) / 19974548255759185070661720405172056341918607167741285494694331667259197759579741023709697621614418079252403755842099032561630645210503687175651572961)
theorem q11EdgeS003G020082F03LogH6_exact : hsum (q11EdgeS003G020082F03LogY ^ 2) 6 0 = q11EdgeS003G020082F03LogH6 := by
  have hBridge1 : q11EdgeS003G020082F03LogY = N3.frac (83278585079) (2282301840631) := rfl
  have hInt2 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83278585079 : Int) * (83278585079 : Int) * (5208901691747650522478161 : Int) = (6935322732760241436241 : Int) * 2282301840631 * 2282301840631 := rfl
  have hBridge6 : (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) = N3.frac (6935322732760241436241) (5208901691747650522478161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F03LogY ^ 2) = (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) := pow_two q11EdgeS003G020082F03LogY
  have hBridge8 : (q11EdgeS003G020082F03LogY ^ 2) = N3.frac (6935322732760241436241) (5208901691747650522478161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G020082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G020082F03LogH5_exact : hsum (q11EdgeS003G020082F03LogY ^ 2) 5 1 = q11EdgeS003G020082F03LogH5 := by
  have hBridge1 : q11EdgeS003G020082F03LogY = N3.frac (83278585079) (2282301840631) := rfl
  have hInt2 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83278585079 : Int) * (83278585079 : Int) * (5208901691747650522478161 : Int) = (6935322732760241436241 : Int) * 2282301840631 * 2282301840631 := rfl
  have hBridge6 : (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) = N3.frac (6935322732760241436241) (5208901691747650522478161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F03LogY ^ 2) = (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) := pow_two q11EdgeS003G020082F03LogY
  have hBridge8 : (q11EdgeS003G020082F03LogY ^ 2) = N3.frac (6935322732760241436241) (5208901691747650522478161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6935322732760241436241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5208901691747650522478161 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G020082F03LogY ^ 2) * q11EdgeS003G020082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082F03LogY ^ 2) * q11EdgeS003G020082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082F03LogY ^ 2) * q11EdgeS003G020082F03LogH6)) = q11EdgeS003G020082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F03LogY ^ 2) 5 0 q11EdgeS003G020082F03LogH6 q11EdgeS003G020082F03LogH5 q11EdgeS003G020082F03LogH6_exact hBridge32
theorem q11EdgeS003G020082F03LogH4_exact : hsum (q11EdgeS003G020082F03LogY ^ 2) 4 2 = q11EdgeS003G020082F03LogH4 := by
  have hBridge1 : q11EdgeS003G020082F03LogY = N3.frac (83278585079) (2282301840631) := rfl
  have hInt2 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83278585079 : Int) * (83278585079 : Int) * (5208901691747650522478161 : Int) = (6935322732760241436241 : Int) * 2282301840631 * 2282301840631 := rfl
  have hBridge6 : (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) = N3.frac (6935322732760241436241) (5208901691747650522478161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F03LogY ^ 2) = (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) := pow_two q11EdgeS003G020082F03LogY
  have hBridge8 : (q11EdgeS003G020082F03LogY ^ 2) = N3.frac (6935322732760241436241) (5208901691747650522478161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F03LogH4 = N3.frac (57360336513818997920185940) (515681267483017401725337939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57297918609224155747259771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6935322732760241436241 : Int) * (1 : Int) * (57297918609224155747259771 : Int) = (6935322732760241436241 : Int) * 5208901691747650522478161 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G020082F03LogY ^ 2) * q11EdgeS003G020082F03LogH5) = N3.frac (6935322732760241436241) (57297918609224155747259771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57297918609224155747259771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (515681267483017401725337939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57297918609224155747259771 + (6935322732760241436241 : Int) * 9) * (515681267483017401725337939 : Int) = (57360336513818997920185940 : Int) * 9 * 57297918609224155747259771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082F03LogY ^ 2) * q11EdgeS003G020082F03LogH5)) = N3.frac (57360336513818997920185940) (515681267483017401725337939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (515681267483017401725337939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (515681267483017401725337939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57360336513818997920185940 : Int) * 515681267483017401725337939 = (57360336513818997920185940 : Int) * 515681267483017401725337939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082F03LogY ^ 2) * q11EdgeS003G020082F03LogH5)) = q11EdgeS003G020082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F03LogY ^ 2) 4 1 q11EdgeS003G020082F03LogH5 q11EdgeS003G020082F03LogH4 q11EdgeS003G020082F03LogH5_exact hBridge32
theorem q11EdgeS003G020082F03LogH3_exact : hsum (q11EdgeS003G020082F03LogY ^ 2) 3 3 = q11EdgeS003G020082F03LogH3 := by
  have hBridge1 : q11EdgeS003G020082F03LogY = N3.frac (83278585079) (2282301840631) := rfl
  have hInt2 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83278585079 : Int) * (83278585079 : Int) * (5208901691747650522478161 : Int) = (6935322732760241436241 : Int) * 2282301840631 * 2282301840631 := rfl
  have hBridge6 : (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) = N3.frac (6935322732760241436241) (5208901691747650522478161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F03LogY ^ 2) = (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) := pow_two q11EdgeS003G020082F03LogY
  have hBridge8 : (q11EdgeS003G020082F03LogY ^ 2) = N3.frac (6935322732760241436241) (5208901691747650522478161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F03LogH3 = N3.frac (2688917713715343490326584378788435334962523094810959) (18802931186164034186867921555556741804823004305751253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F03LogH4 = N3.frac (57360336513818997920185940) (515681267483017401725337939) := rfl
  have hInt19 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (515681267483017401725337939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2686133026594862026695417365079534543546143472250179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6935322732760241436241 : Int) * (57360336513818997920185940 : Int) * (2686133026594862026695417365079534543546143472250179 : Int) = (397812445783066233023859101271541630911374651540 : Int) * 5208901691747650522478161 * 515681267483017401725337939 := rfl
  have hBridge23 : ((q11EdgeS003G020082F03LogY ^ 2) * q11EdgeS003G020082F03LogH4) = N3.frac (397812445783066233023859101271541630911374651540) (2686133026594862026695417365079534543546143472250179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2686133026594862026695417365079534543546143472250179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18802931186164034186867921555556741804823004305751253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2686133026594862026695417365079534543546143472250179 + (397812445783066233023859101271541630911374651540 : Int) * 7) * (18802931186164034186867921555556741804823004305751253 : Int) = (2688917713715343490326584378788435334962523094810959 : Int) * 7 * 2686133026594862026695417365079534543546143472250179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082F03LogY ^ 2) * q11EdgeS003G020082F03LogH4)) = N3.frac (2688917713715343490326584378788435334962523094810959) (18802931186164034186867921555556741804823004305751253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18802931186164034186867921555556741804823004305751253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18802931186164034186867921555556741804823004305751253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2688917713715343490326584378788435334962523094810959 : Int) * 18802931186164034186867921555556741804823004305751253 = (2688917713715343490326584378788435334962523094810959 : Int) * 18802931186164034186867921555556741804823004305751253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082F03LogY ^ 2) * q11EdgeS003G020082F03LogH4)) = q11EdgeS003G020082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F03LogY ^ 2) 3 2 q11EdgeS003G020082F03LogH4 q11EdgeS003G020082F03LogH3 q11EdgeS003G020082F03LogH4_exact hBridge32
theorem q11EdgeS003G020082F03LogH2_exact : hsum (q11EdgeS003G020082F03LogY ^ 2) 2 4 = q11EdgeS003G020082F03LogH2 := by
  have hBridge1 : q11EdgeS003G020082F03LogY = N3.frac (83278585079) (2282301840631) := rfl
  have hInt2 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83278585079 : Int) * (83278585079 : Int) * (5208901691747650522478161 : Int) = (6935322732760241436241 : Int) * 2282301840631 * 2282301840631 := rfl
  have hBridge6 : (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) = N3.frac (6935322732760241436241) (5208901691747650522478161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F03LogY ^ 2) = (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) := pow_two q11EdgeS003G020082F03LogY
  have hBridge8 : (q11EdgeS003G020082F03LogY ^ 2) = N3.frac (6935322732760241436241) (5208901691747650522478161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F03LogH2 = N3.frac (98035862626156753387565869308467151013464699412059943770382608487869123711328) (489713100327122474024072871503699453402434706669248456410039837347231954428665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F03LogH3 = N3.frac (2688917713715343490326584378788435334962523094810959) (18802931186164034186867921555556741804823004305751253) := rfl
  have hInt19 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18802931186164034186867921555556741804823004305751253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97942620065424494804814574300739890680486941333849691282007967469446390885733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6935322732760241436241 : Int) * (2688917713715343490326584378788435334962523094810959 : Int) * (97942620065424494804814574300739890680486941333849691282007967469446390885733 : Int) = (18648512146451716550259001545452066595551615642050497674928203684546565119 : Int) * 5208901691747650522478161 * 18802931186164034186867921555556741804823004305751253 := rfl
  have hBridge23 : ((q11EdgeS003G020082F03LogY ^ 2) * q11EdgeS003G020082F03LogH3) = N3.frac (18648512146451716550259001545452066595551615642050497674928203684546565119) (97942620065424494804814574300739890680486941333849691282007967469446390885733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97942620065424494804814574300739890680486941333849691282007967469446390885733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (489713100327122474024072871503699453402434706669248456410039837347231954428665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 97942620065424494804814574300739890680486941333849691282007967469446390885733 + (18648512146451716550259001545452066595551615642050497674928203684546565119 : Int) * 5) * (489713100327122474024072871503699453402434706669248456410039837347231954428665 : Int) = (98035862626156753387565869308467151013464699412059943770382608487869123711328 : Int) * 5 * 97942620065424494804814574300739890680486941333849691282007967469446390885733 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082F03LogY ^ 2) * q11EdgeS003G020082F03LogH3)) = N3.frac (98035862626156753387565869308467151013464699412059943770382608487869123711328) (489713100327122474024072871503699453402434706669248456410039837347231954428665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (489713100327122474024072871503699453402434706669248456410039837347231954428665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (489713100327122474024072871503699453402434706669248456410039837347231954428665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98035862626156753387565869308467151013464699412059943770382608487869123711328 : Int) * 489713100327122474024072871503699453402434706669248456410039837347231954428665 = (98035862626156753387565869308467151013464699412059943770382608487869123711328 : Int) * 489713100327122474024072871503699453402434706669248456410039837347231954428665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082F03LogY ^ 2) * q11EdgeS003G020082F03LogH3)) = q11EdgeS003G020082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F03LogY ^ 2) 2 3 q11EdgeS003G020082F03LogH3 q11EdgeS003G020082F03LogH2 q11EdgeS003G020082F03LogH3_exact hBridge32
theorem q11EdgeS003G020082F03LogH1_exact : hsum (q11EdgeS003G020082F03LogY ^ 2) 1 5 = q11EdgeS003G020082F03LogH1 := by
  have hBridge1 : q11EdgeS003G020082F03LogY = N3.frac (83278585079) (2282301840631) := rfl
  have hInt2 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83278585079 : Int) * (83278585079 : Int) * (5208901691747650522478161 : Int) = (6935322732760241436241 : Int) * 2282301840631 * 2282301840631 := rfl
  have hBridge6 : (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) = N3.frac (6935322732760241436241) (5208901691747650522478161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F03LogY ^ 2) = (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) := pow_two q11EdgeS003G020082F03LogY
  have hBridge8 : (q11EdgeS003G020082F03LogY ^ 2) = N3.frac (6935322732760241436241) (5208901691747650522478161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F03LogH1 = N3.frac (850969042601675332885260121467275894014867144891281545919434077324143930652125059578136159965233066403) (2550867396764935163432069949310392527831322376665062681143938369693696523191642182021976377574694885065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F03LogH2 = N3.frac (98035862626156753387565869308467151013464699412059943770382608487869123711328) (489713100327122474024072871503699453402434706669248456410039837347231954428665) := rfl
  have hInt19 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (489713100327122474024072871503699453402434706669248456410039837347231954428665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2550867396764935163432069949310392527831322376665062681143938369693696523191642182021976377574694885065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6935322732760241436241 : Int) * (98035862626156753387565869308467151013464699412059943770382608487869123711328 : Int) * (2550867396764935163432069949310392527831322376665062681143938369693696523191642182021976377574694885065 : Int) = (679910346696945074570138363811718071093019336260652204787954092911756254910998904144034107001438048 : Int) * 5208901691747650522478161 * 489713100327122474024072871503699453402434706669248456410039837347231954428665 := rfl
  have hBridge23 : ((q11EdgeS003G020082F03LogY ^ 2) * q11EdgeS003G020082F03LogH2) = N3.frac (679910346696945074570138363811718071093019336260652204787954092911756254910998904144034107001438048) (2550867396764935163432069949310392527831322376665062681143938369693696523191642182021976377574694885065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2550867396764935163432069949310392527831322376665062681143938369693696523191642182021976377574694885065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2550867396764935163432069949310392527831322376665062681143938369693696523191642182021976377574694885065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2550867396764935163432069949310392527831322376665062681143938369693696523191642182021976377574694885065 + (679910346696945074570138363811718071093019336260652204787954092911756254910998904144034107001438048 : Int) * 3) * (2550867396764935163432069949310392527831322376665062681143938369693696523191642182021976377574694885065 : Int) = (850969042601675332885260121467275894014867144891281545919434077324143930652125059578136159965233066403 : Int) * 3 * 2550867396764935163432069949310392527831322376665062681143938369693696523191642182021976377574694885065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082F03LogY ^ 2) * q11EdgeS003G020082F03LogH2)) = N3.frac (850969042601675332885260121467275894014867144891281545919434077324143930652125059578136159965233066403) (2550867396764935163432069949310392527831322376665062681143938369693696523191642182021976377574694885065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2550867396764935163432069949310392527831322376665062681143938369693696523191642182021976377574694885065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2550867396764935163432069949310392527831322376665062681143938369693696523191642182021976377574694885065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (850969042601675332885260121467275894014867144891281545919434077324143930652125059578136159965233066403 : Int) * 2550867396764935163432069949310392527831322376665062681143938369693696523191642182021976377574694885065 = (850969042601675332885260121467275894014867144891281545919434077324143930652125059578136159965233066403 : Int) * 2550867396764935163432069949310392527831322376665062681143938369693696523191642182021976377574694885065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082F03LogY ^ 2) * q11EdgeS003G020082F03LogH2)) = q11EdgeS003G020082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F03LogY ^ 2) 1 4 q11EdgeS003G020082F03LogH2 q11EdgeS003G020082F03LogH1 q11EdgeS003G020082F03LogH2_exact hBridge32
theorem q11EdgeS003G020082F03LogH0_exact : hsum (q11EdgeS003G020082F03LogY ^ 2) 0 6 = q11EdgeS003G020082F03LogH0 := by
  have hBridge1 : q11EdgeS003G020082F03LogY = N3.frac (83278585079) (2282301840631) := rfl
  have hInt2 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83278585079 : Int) * (83278585079 : Int) * (5208901691747650522478161 : Int) = (6935322732760241436241 : Int) * 2282301840631 * 2282301840631 := rfl
  have hBridge6 : (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) = N3.frac (6935322732760241436241) (5208901691747650522478161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F03LogY ^ 2) = (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) := pow_two q11EdgeS003G020082F03LogY
  have hBridge8 : (q11EdgeS003G020082F03LogY ^ 2) = N3.frac (6935322732760241436241) (5208901691747650522478161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F03LogH0 = N3.frac (13293119243378826661555067652172339045553690297864850347263988163891117558100063919807870435662101636330245733086095456111276588) (13287217498432796044270480714133848493918610203066978244795922059965807087609553579466126558962671137187329116402070934867565465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F03LogH1 = N3.frac (850969042601675332885260121467275894014867144891281545919434077324143930652125059578136159965233066403) (2550867396764935163432069949310392527831322376665062681143938369693696523191642182021976377574694885065) := rfl
  have hInt19 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2550867396764935163432069949310392527831322376665062681143938369693696523191642182021976377574694885065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13287217498432796044270480714133848493918610203066978244795922059965807087609553579466126558962671137187329116402070934867565465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6935322732760241436241 : Int) * (850969042601675332885260121467275894014867144891281545919434077324143930652125059578136159965233066403 : Int) * (13287217498432796044270480714133848493918610203066978244795922059965807087609553579466126558962671137187329116402070934867565465 : Int) = (5901744946030617284586938038490551635080094797872102468066103925310470490510340341743876699430499142916616684024521243711123 : Int) * 5208901691747650522478161 * 2550867396764935163432069949310392527831322376665062681143938369693696523191642182021976377574694885065 := rfl
  have hBridge23 : ((q11EdgeS003G020082F03LogY ^ 2) * q11EdgeS003G020082F03LogH1) = N3.frac (5901744946030617284586938038490551635080094797872102468066103925310470490510340341743876699430499142916616684024521243711123) (13287217498432796044270480714133848493918610203066978244795922059965807087609553579466126558962671137187329116402070934867565465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13287217498432796044270480714133848493918610203066978244795922059965807087609553579466126558962671137187329116402070934867565465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13287217498432796044270480714133848493918610203066978244795922059965807087609553579466126558962671137187329116402070934867565465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13287217498432796044270480714133848493918610203066978244795922059965807087609553579466126558962671137187329116402070934867565465 + (5901744946030617284586938038490551635080094797872102468066103925310470490510340341743876699430499142916616684024521243711123 : Int) * 1) * (13287217498432796044270480714133848493918610203066978244795922059965807087609553579466126558962671137187329116402070934867565465 : Int) = (13293119243378826661555067652172339045553690297864850347263988163891117558100063919807870435662101636330245733086095456111276588 : Int) * 1 * 13287217498432796044270480714133848493918610203066978244795922059965807087609553579466126558962671137187329116402070934867565465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082F03LogY ^ 2) * q11EdgeS003G020082F03LogH1)) = N3.frac (13293119243378826661555067652172339045553690297864850347263988163891117558100063919807870435662101636330245733086095456111276588) (13287217498432796044270480714133848493918610203066978244795922059965807087609553579466126558962671137187329116402070934867565465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13287217498432796044270480714133848493918610203066978244795922059965807087609553579466126558962671137187329116402070934867565465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13287217498432796044270480714133848493918610203066978244795922059965807087609553579466126558962671137187329116402070934867565465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13293119243378826661555067652172339045553690297864850347263988163891117558100063919807870435662101636330245733086095456111276588 : Int) * 13287217498432796044270480714133848493918610203066978244795922059965807087609553579466126558962671137187329116402070934867565465 = (13293119243378826661555067652172339045553690297864850347263988163891117558100063919807870435662101636330245733086095456111276588 : Int) * 13287217498432796044270480714133848493918610203066978244795922059965807087609553579466126558962671137187329116402070934867565465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082F03LogY ^ 2) * q11EdgeS003G020082F03LogH1)) = q11EdgeS003G020082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F03LogY ^ 2) 0 5 q11EdgeS003G020082F03LogH1 q11EdgeS003G020082F03LogH0 q11EdgeS003G020082F03LogH1_exact hBridge32
theorem q11EdgeS003G020082F03LogP0_exact : (q11EdgeS003G020082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G020082F03LogP0 := by
  have hBridge1 : q11EdgeS003G020082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G020082F03LogP1_exact : (q11EdgeS003G020082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G020082F03LogP1 := by
  have hBridge1 : q11EdgeS003G020082F03LogP1 = N3.frac (6935322732760241436241) (5208901691747650522478161) := rfl
  have hBridge2 : q11EdgeS003G020082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082F03LogY = N3.frac (83278585079) (2282301840631) := rfl
  have hInt4 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83278585079 : Int) * (83278585079 : Int) * (5208901691747650522478161 : Int) = (6935322732760241436241 : Int) * 2282301840631 * 2282301840631 := rfl
  have hBridge8 : (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) = N3.frac (6935322732760241436241) (5208901691747650522478161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F03LogY ^ 2) = (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) := pow_two q11EdgeS003G020082F03LogY
  have hBridge10 : (q11EdgeS003G020082F03LogY ^ 2) = N3.frac (6935322732760241436241) (5208901691747650522478161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6935322732760241436241 : Int) * (5208901691747650522478161 : Int) = (6935322732760241436241 : Int) * 1 * 5208901691747650522478161 := rfl
  have hBridge15 : (q11EdgeS003G020082F03LogP0 * (q11EdgeS003G020082F03LogY ^ 2)) = N3.frac (6935322732760241436241) (5208901691747650522478161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6935322732760241436241 : Int) * 5208901691747650522478161 = (6935322732760241436241 : Int) * 5208901691747650522478161 := rfl
  have hBridge19 : (q11EdgeS003G020082F03LogP0 * (q11EdgeS003G020082F03LogY ^ 2)) = q11EdgeS003G020082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F03LogY ^ 2) 0 q11EdgeS003G020082F03LogP0 q11EdgeS003G020082F03LogP1 q11EdgeS003G020082F03LogP0_exact hBridge19
theorem q11EdgeS003G020082F03LogP2_exact : (q11EdgeS003G020082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G020082F03LogP2 := by
  have hBridge1 : q11EdgeS003G020082F03LogP2 = N3.frac (48098701407540983253719038902201778468210081) (27132656834291535623186033990702369126728721941921) := rfl
  have hBridge2 : q11EdgeS003G020082F03LogP1 = N3.frac (6935322732760241436241) (5208901691747650522478161) := rfl
  have hBridge3 : q11EdgeS003G020082F03LogY = N3.frac (83278585079) (2282301840631) := rfl
  have hInt4 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83278585079 : Int) * (83278585079 : Int) * (5208901691747650522478161 : Int) = (6935322732760241436241 : Int) * 2282301840631 * 2282301840631 := rfl
  have hBridge8 : (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) = N3.frac (6935322732760241436241) (5208901691747650522478161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F03LogY ^ 2) = (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) := pow_two q11EdgeS003G020082F03LogY
  have hBridge10 : (q11EdgeS003G020082F03LogY ^ 2) = N3.frac (6935322732760241436241) (5208901691747650522478161) := hBridge9.trans hBridge8
  have hInt11 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27132656834291535623186033990702369126728721941921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6935322732760241436241 : Int) * (6935322732760241436241 : Int) * (27132656834291535623186033990702369126728721941921 : Int) = (48098701407540983253719038902201778468210081 : Int) * 5208901691747650522478161 * 5208901691747650522478161 := rfl
  have hBridge15 : (q11EdgeS003G020082F03LogP1 * (q11EdgeS003G020082F03LogY ^ 2)) = N3.frac (48098701407540983253719038902201778468210081) (27132656834291535623186033990702369126728721941921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27132656834291535623186033990702369126728721941921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27132656834291535623186033990702369126728721941921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48098701407540983253719038902201778468210081 : Int) * 27132656834291535623186033990702369126728721941921 = (48098701407540983253719038902201778468210081 : Int) * 27132656834291535623186033990702369126728721941921 := rfl
  have hBridge19 : (q11EdgeS003G020082F03LogP1 * (q11EdgeS003G020082F03LogY ^ 2)) = q11EdgeS003G020082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F03LogY ^ 2) 1 q11EdgeS003G020082F03LogP1 q11EdgeS003G020082F03LogP2 q11EdgeS003G020082F03LogP1_exact hBridge19
theorem q11EdgeS003G020082F03LogP3_exact : (q11EdgeS003G020082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G020082F03LogP3 := by
  have hBridge1 : q11EdgeS003G020082F03LogP3 = N3.frac (333580017287966003220544939416509010501101546110717832939954945521) (141331342085749631752979183695151357403300059644804749324686821745232887281) := rfl
  have hBridge2 : q11EdgeS003G020082F03LogP2 = N3.frac (48098701407540983253719038902201778468210081) (27132656834291535623186033990702369126728721941921) := rfl
  have hBridge3 : q11EdgeS003G020082F03LogY = N3.frac (83278585079) (2282301840631) := rfl
  have hInt4 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83278585079 : Int) * (83278585079 : Int) * (5208901691747650522478161 : Int) = (6935322732760241436241 : Int) * 2282301840631 * 2282301840631 := rfl
  have hBridge8 : (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) = N3.frac (6935322732760241436241) (5208901691747650522478161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F03LogY ^ 2) = (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) := pow_two q11EdgeS003G020082F03LogY
  have hBridge10 : (q11EdgeS003G020082F03LogY ^ 2) = N3.frac (6935322732760241436241) (5208901691747650522478161) := hBridge9.trans hBridge8
  have hInt11 : (27132656834291535623186033990702369126728721941921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (141331342085749631752979183695151357403300059644804749324686821745232887281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48098701407540983253719038902201778468210081 : Int) * (6935322732760241436241 : Int) * (141331342085749631752979183695151357403300059644804749324686821745232887281 : Int) = (333580017287966003220544939416509010501101546110717832939954945521 : Int) * 27132656834291535623186033990702369126728721941921 * 5208901691747650522478161 := rfl
  have hBridge15 : (q11EdgeS003G020082F03LogP2 * (q11EdgeS003G020082F03LogY ^ 2)) = N3.frac (333580017287966003220544939416509010501101546110717832939954945521) (141331342085749631752979183695151357403300059644804749324686821745232887281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (141331342085749631752979183695151357403300059644804749324686821745232887281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (141331342085749631752979183695151357403300059644804749324686821745232887281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (333580017287966003220544939416509010501101546110717832939954945521 : Int) * 141331342085749631752979183695151357403300059644804749324686821745232887281 = (333580017287966003220544939416509010501101546110717832939954945521 : Int) * 141331342085749631752979183695151357403300059644804749324686821745232887281 := rfl
  have hBridge19 : (q11EdgeS003G020082F03LogP2 * (q11EdgeS003G020082F03LogY ^ 2)) = q11EdgeS003G020082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F03LogY ^ 2) 2 q11EdgeS003G020082F03LogP2 q11EdgeS003G020082F03LogP3 q11EdgeS003G020082F03LogP2_exact hBridge19
theorem q11EdgeS003G020082F03LogP4_exact : (q11EdgeS003G020082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G020082F03LogP4 := by
  have hBridge1 : q11EdgeS003G020082F03LogP4 = N3.frac (2313485077091784963622931411736845272831807406431682766154045737645375330668715950026561) (736181066887427175593670981041960325492445130350667440445581059074659891252999186730729113297170241) := rfl
  have hBridge2 : q11EdgeS003G020082F03LogP3 = N3.frac (333580017287966003220544939416509010501101546110717832939954945521) (141331342085749631752979183695151357403300059644804749324686821745232887281) := rfl
  have hBridge3 : q11EdgeS003G020082F03LogY = N3.frac (83278585079) (2282301840631) := rfl
  have hInt4 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83278585079 : Int) * (83278585079 : Int) * (5208901691747650522478161 : Int) = (6935322732760241436241 : Int) * 2282301840631 * 2282301840631 := rfl
  have hBridge8 : (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) = N3.frac (6935322732760241436241) (5208901691747650522478161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F03LogY ^ 2) = (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) := pow_two q11EdgeS003G020082F03LogY
  have hBridge10 : (q11EdgeS003G020082F03LogY ^ 2) = N3.frac (6935322732760241436241) (5208901691747650522478161) := hBridge9.trans hBridge8
  have hInt11 : (141331342085749631752979183695151357403300059644804749324686821745232887281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (736181066887427175593670981041960325492445130350667440445581059074659891252999186730729113297170241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (333580017287966003220544939416509010501101546110717832939954945521 : Int) * (6935322732760241436241 : Int) * (736181066887427175593670981041960325492445130350667440445581059074659891252999186730729113297170241 : Int) = (2313485077091784963622931411736845272831807406431682766154045737645375330668715950026561 : Int) * 141331342085749631752979183695151357403300059644804749324686821745232887281 * 5208901691747650522478161 := rfl
  have hBridge15 : (q11EdgeS003G020082F03LogP3 * (q11EdgeS003G020082F03LogY ^ 2)) = N3.frac (2313485077091784963622931411736845272831807406431682766154045737645375330668715950026561) (736181066887427175593670981041960325492445130350667440445581059074659891252999186730729113297170241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (736181066887427175593670981041960325492445130350667440445581059074659891252999186730729113297170241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (736181066887427175593670981041960325492445130350667440445581059074659891252999186730729113297170241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2313485077091784963622931411736845272831807406431682766154045737645375330668715950026561 : Int) * 736181066887427175593670981041960325492445130350667440445581059074659891252999186730729113297170241 = (2313485077091784963622931411736845272831807406431682766154045737645375330668715950026561 : Int) * 736181066887427175593670981041960325492445130350667440445581059074659891252999186730729113297170241 := rfl
  have hBridge19 : (q11EdgeS003G020082F03LogP3 * (q11EdgeS003G020082F03LogY ^ 2)) = q11EdgeS003G020082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F03LogY ^ 2) 3 q11EdgeS003G020082F03LogP3 q11EdgeS003G020082F03LogP4 q11EdgeS003G020082F03LogP3_exact hBridge19
theorem q11EdgeS003G020082F03LogP5_exact : (q11EdgeS003G020082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G020082F03LogP5 := by
  have hBridge1 : q11EdgeS003G020082F03LogP5 = N3.frac (16044765647056235926400288504422419937858628893027657253014317345047119160899086912389279415900109516737997201) (3834694804742509680886141620240648915993826898432028353476456582962714888199005362039286164202791092983356166349804021606801) := rfl
  have hBridge2 : q11EdgeS003G020082F03LogP4 = N3.frac (2313485077091784963622931411736845272831807406431682766154045737645375330668715950026561) (736181066887427175593670981041960325492445130350667440445581059074659891252999186730729113297170241) := rfl
  have hBridge3 : q11EdgeS003G020082F03LogY = N3.frac (83278585079) (2282301840631) := rfl
  have hInt4 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83278585079 : Int) * (83278585079 : Int) * (5208901691747650522478161 : Int) = (6935322732760241436241 : Int) * 2282301840631 * 2282301840631 := rfl
  have hBridge8 : (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) = N3.frac (6935322732760241436241) (5208901691747650522478161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F03LogY ^ 2) = (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) := pow_two q11EdgeS003G020082F03LogY
  have hBridge10 : (q11EdgeS003G020082F03LogY ^ 2) = N3.frac (6935322732760241436241) (5208901691747650522478161) := hBridge9.trans hBridge8
  have hInt11 : (736181066887427175593670981041960325492445130350667440445581059074659891252999186730729113297170241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3834694804742509680886141620240648915993826898432028353476456582962714888199005362039286164202791092983356166349804021606801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2313485077091784963622931411736845272831807406431682766154045737645375330668715950026561 : Int) * (6935322732760241436241 : Int) * (3834694804742509680886141620240648915993826898432028353476456582962714888199005362039286164202791092983356166349804021606801 : Int) = (16044765647056235926400288504422419937858628893027657253014317345047119160899086912389279415900109516737997201 : Int) * 736181066887427175593670981041960325492445130350667440445581059074659891252999186730729113297170241 * 5208901691747650522478161 := rfl
  have hBridge15 : (q11EdgeS003G020082F03LogP4 * (q11EdgeS003G020082F03LogY ^ 2)) = N3.frac (16044765647056235926400288504422419937858628893027657253014317345047119160899086912389279415900109516737997201) (3834694804742509680886141620240648915993826898432028353476456582962714888199005362039286164202791092983356166349804021606801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3834694804742509680886141620240648915993826898432028353476456582962714888199005362039286164202791092983356166349804021606801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3834694804742509680886141620240648915993826898432028353476456582962714888199005362039286164202791092983356166349804021606801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16044765647056235926400288504422419937858628893027657253014317345047119160899086912389279415900109516737997201 : Int) * 3834694804742509680886141620240648915993826898432028353476456582962714888199005362039286164202791092983356166349804021606801 = (16044765647056235926400288504422419937858628893027657253014317345047119160899086912389279415900109516737997201 : Int) * 3834694804742509680886141620240648915993826898432028353476456582962714888199005362039286164202791092983356166349804021606801 := rfl
  have hBridge19 : (q11EdgeS003G020082F03LogP4 * (q11EdgeS003G020082F03LogY ^ 2)) = q11EdgeS003G020082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F03LogY ^ 2) 4 q11EdgeS003G020082F03LogP4 q11EdgeS003G020082F03LogP5 q11EdgeS003G020082F03LogP4_exact hBridge19
theorem q11EdgeS003G020082F03LogP6_exact : (q11EdgeS003G020082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G020082F03LogP6 := by
  have hBridge1 : q11EdgeS003G020082F03LogP6 = N3.frac (111275627933839697582387290290460990027159838777885185651185236705534258472630982860238454569332023692757523307041760553386077961441) (19974548255759185070661720405172056341918607167741285494694331667259197759579741023709697621614418079252403755842099032561630645210503687175651572961) := rfl
  have hBridge2 : q11EdgeS003G020082F03LogP5 = N3.frac (16044765647056235926400288504422419937858628893027657253014317345047119160899086912389279415900109516737997201) (3834694804742509680886141620240648915993826898432028353476456582962714888199005362039286164202791092983356166349804021606801) := rfl
  have hBridge3 : q11EdgeS003G020082F03LogY = N3.frac (83278585079) (2282301840631) := rfl
  have hInt4 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83278585079 : Int) * (83278585079 : Int) * (5208901691747650522478161 : Int) = (6935322732760241436241 : Int) * 2282301840631 * 2282301840631 := rfl
  have hBridge8 : (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) = N3.frac (6935322732760241436241) (5208901691747650522478161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F03LogY ^ 2) = (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) := pow_two q11EdgeS003G020082F03LogY
  have hBridge10 : (q11EdgeS003G020082F03LogY ^ 2) = N3.frac (6935322732760241436241) (5208901691747650522478161) := hBridge9.trans hBridge8
  have hInt11 : (3834694804742509680886141620240648915993826898432028353476456582962714888199005362039286164202791092983356166349804021606801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19974548255759185070661720405172056341918607167741285494694331667259197759579741023709697621614418079252403755842099032561630645210503687175651572961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16044765647056235926400288504422419937858628893027657253014317345047119160899086912389279415900109516737997201 : Int) * (6935322732760241436241 : Int) * (19974548255759185070661720405172056341918607167741285494694331667259197759579741023709697621614418079252403755842099032561630645210503687175651572961 : Int) = (111275627933839697582387290290460990027159838777885185651185236705534258472630982860238454569332023692757523307041760553386077961441 : Int) * 3834694804742509680886141620240648915993826898432028353476456582962714888199005362039286164202791092983356166349804021606801 * 5208901691747650522478161 := rfl
  have hBridge15 : (q11EdgeS003G020082F03LogP5 * (q11EdgeS003G020082F03LogY ^ 2)) = N3.frac (111275627933839697582387290290460990027159838777885185651185236705534258472630982860238454569332023692757523307041760553386077961441) (19974548255759185070661720405172056341918607167741285494694331667259197759579741023709697621614418079252403755842099032561630645210503687175651572961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19974548255759185070661720405172056341918607167741285494694331667259197759579741023709697621614418079252403755842099032561630645210503687175651572961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19974548255759185070661720405172056341918607167741285494694331667259197759579741023709697621614418079252403755842099032561630645210503687175651572961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (111275627933839697582387290290460990027159838777885185651185236705534258472630982860238454569332023692757523307041760553386077961441 : Int) * 19974548255759185070661720405172056341918607167741285494694331667259197759579741023709697621614418079252403755842099032561630645210503687175651572961 = (111275627933839697582387290290460990027159838777885185651185236705534258472630982860238454569332023692757523307041760553386077961441 : Int) * 19974548255759185070661720405172056341918607167741285494694331667259197759579741023709697621614418079252403755842099032561630645210503687175651572961 := rfl
  have hBridge19 : (q11EdgeS003G020082F03LogP5 * (q11EdgeS003G020082F03LogY ^ 2)) = q11EdgeS003G020082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F03LogY ^ 2) 5 q11EdgeS003G020082F03LogP5 q11EdgeS003G020082F03LogP6 q11EdgeS003G020082F03LogP5_exact hBridge19
def q11EdgeS003G020082F03LogPositive : QI := ⟨((972723102135 : Rat) / 274877906944), ((1945446204271 : Rat) / 549755813888)⟩
theorem q11EdgeS003G020082F03LogPositive_exact : logPos q11EdgeS003G020082F03LogArgument q11EdgeS003G020082F03LogK = q11EdgeS003G020082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G020082F03LogArgument q11EdgeS003G020082F03LogK q11EdgeS003G020082F03LogDown q11EdgeS003G020082F03LogUp q11EdgeS003G020082F03LogY q11EdgeS003G020082F03LogH0 q11EdgeS003G020082F03LogP6 q11EdgeS003G020082F03LogPositive
    q11EdgeS003G020082F03LogDown_exact q11EdgeS003G020082F03LogUp_exact q11EdgeS003G020082F03LogY_exact q11EdgeS003G020082F03LogH0_exact q11EdgeS003G020082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F03LogDown = N3.frac (1182790212855) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G020082F03LogUp = N3.frac (147848776607) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G020082F03LogY = N3.frac (83278585079) (2282301840631) := rfl
  have hBridge7 : q11EdgeS003G020082F03LogH0 = N3.frac (13293119243378826661555067652172339045553690297864850347263988163891117558100063919807870435662101636330245733086095456111276588) (13287217498432796044270480714133848493918610203066978244795922059965807087609553579466126558962671137187329116402070934867565465) := rfl
  have hBridge8 : q11EdgeS003G020082F03LogP6 = N3.frac (111275627933839697582387290290460990027159838777885185651185236705534258472630982860238454569332023692757523307041760553386077961441) (19974548255759185070661720405172056341918607167741285494694331667259197759579741023709697621614418079252403755842099032561630645210503687175651572961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1182790212855 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1182790212854 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G020082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2282301840631 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2282301840630 rfl
  have hInt15 : (0 : Int) * 2282301840631 ≤ (83278585079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83278585079 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G020082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13287217498432796044270480714133848493918610203066978244795922059965807087609553579466126558962671137187329116402070934867565465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30325440953537601769694333895486869754570131276365181129472966614422778672974749608275755171836498686422979154615225346908471576991389408415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83278585079 : Int) * (13293119243378826661555067652172339045553690297864850347263988163891117558100063919807870435662101636330245733086095456111276588 : Int) * (30325440953537601769694333895486869754570131276365181129472966614422778672974749608275755171836498686422979154615225346908471576991389408415 : Int) = (1107032161875015723561507239915034916375576654133154791688226733179455429254626898741057971410095126817073486623787125673678257825058830452 : Int) * 2282301840631 * 13287217498432796044270480714133848493918610203066978244795922059965807087609553579466126558962671137187329116402070934867565465 := rfl
  have hBridge21 : (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogH0) = N3.frac (1107032161875015723561507239915034916375576654133154791688226733179455429254626898741057971410095126817073486623787125673678257825058830452) (30325440953537601769694333895486869754570131276365181129472966614422778672974749608275755171836498686422979154615225346908471576991389408415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (30325440953537601769694333895486869754570131276365181129472966614422778672974749608275755171836498686422979154615225346908471576991389408415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30325440953537601769694333895486869754570131276365181129472966614422778672974749608275755171836498686422979154615225346908471576991389408415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1107032161875015723561507239915034916375576654133154791688226733179455429254626898741057971410095126817073486623787125673678257825058830452 : Int) * (30325440953537601769694333895486869754570131276365181129472966614422778672974749608275755171836498686422979154615225346908471576991389408415 : Int) = (2214064323750031447123014479830069832751153308266309583376453466358910858509253797482115942820190253634146973247574251347356515650117660904 : Int) * 1 * 30325440953537601769694333895486869754570131276365181129472966614422778672974749608275755171836498686422979154615225346908471576991389408415 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogH0)) = N3.frac (2214064323750031447123014479830069832751153308266309583376453466358910858509253797482115942820190253634146973247574251347356515650117660904) (30325440953537601769694333895486869754570131276365181129472966614422778672974749608275755171836498686422979154615225346908471576991389408415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19974548255759185070661720405172056341918607167741285494694331667259197759579741023709697621614418079252403755842099032561630645210503687175651572961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (45587948249891918633055820277877275281408073820923765651350934548908058085653274351430943093615029352045724724389600141413994024510708689695601814775620690778391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83278585079 : Int) * (111275627933839697582387290290460990027159838777885185651185236705534258472630982860238454569332023692757523307041760553386077961441 : Int) * (45587948249891918633055820277877275281408073820923765651350934548908058085653274351430943093615029352045724724389600141413994024510708689695601814775620690778391 : Int) = (9266876848107418238262470566382426180107401154396034816945939752170588414362175899097758905079593239296551160842802696051108615045991199938839 : Int) * 2282301840631 * 19974548255759185070661720405172056341918607167741285494694331667259197759579741023709697621614418079252403755842099032561630645210503687175651572961 := rfl
  have hBridge31 : (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogP6) = N3.frac (9266876848107418238262470566382426180107401154396034816945939752170588414362175899097758905079593239296551160842802696051108615045991199938839) (45587948249891918633055820277877275281408073820923765651350934548908058085653274351430943093615029352045724724389600141413994024510708689695601814775620690778391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2282301840631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (83278585079 : Int) * (83278585079 : Int) * (5208901691747650522478161 : Int) = (6935322732760241436241 : Int) * 2282301840631 * 2282301840631 := rfl
  have hBridge36 : (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) = N3.frac (6935322732760241436241) (5208901691747650522478161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G020082F03LogY ^ 2) = (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogY) := pow_two q11EdgeS003G020082F03LogY
  have hBridge38 : (q11EdgeS003G020082F03LogY ^ 2) = N3.frac (6935322732760241436241) (5208901691747650522478161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5208901691747650522478161 - (6935322732760241436241 : Int) * 1) * (5208901691747650522478161 : Int) = (5201966369014890281041920 : Int) * 1 * 5208901691747650522478161 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G020082F03LogY ^ 2)) = N3.frac (5201966369014890281041920) (5208901691747650522478161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (45587948249891918633055820277877275281408073820923765651350934548908058085653274351430943093615029352045724724389600141413994024510708689695601814775620690778391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5208901691747650522478161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (45527250783794935157686330058692236515542371587567525733660996574783856638408362838719886433337445759613212952206871128247746523277593585789885612269611012587520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5201966369014890281041920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (9266876848107418238262470566382426180107401154396034816945939752170588414362175899097758905079593239296551160842802696051108615045991199938839 : Int) * 5208901691747650522478161 * (45527250783794935157686330058692236515542371587567525733660996574783856638408362838719886433337445759613212952206871128247746523277593585789885612269611012587520 : Int) = (9266876848107418238262470566382426180107401154396034816945939752170588414362175899097758905079593239296551160842802696051108615045991199938839 : Int) * 45587948249891918633055820277877275281408073820923765651350934548908058085653274351430943093615029352045724724389600141413994024510708689695601814775620690778391 * (5201966369014890281041920 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogP6) / ((1 : Rat) - (q11EdgeS003G020082F03LogY ^ 2))) = N3.frac (9266876848107418238262470566382426180107401154396034816945939752170588414362175899097758905079593239296551160842802696051108615045991199938839) (45527250783794935157686330058692236515542371587567525733660996574783856638408362838719886433337445759613212952206871128247746523277593585789885612269611012587520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (45527250783794935157686330058692236515542371587567525733660996574783856638408362838719886433337445759613212952206871128247746523277593585789885612269611012587520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (22763625391897467578843165029346118257771185793783762866830498287391928319204181419359943216668722879806606476103435564123873261638796792894942806134805506293760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (9266876848107418238262470566382426180107401154396034816945939752170588414362175899097758905079593239296551160842802696051108615045991199938839 : Int) * (22763625391897467578843165029346118257771185793783762866830498287391928319204181419359943216668722879806606476103435564123873261638796792894942806134805506293760 : Int) = (9266876848107418238262470566382426180107401154396034816945939752170588414362175899097758905079593239296551160842802696051108615045991199938839 : Int) * 1 * 45527250783794935157686330058692236515542371587567525733660996574783856638408362838719886433337445759613212952206871128247746523277593585789885612269611012587520 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogP6) / ((1 : Rat) - (q11EdgeS003G020082F03LogY ^ 2)))) = N3.frac (9266876848107418238262470566382426180107401154396034816945939752170588414362175899097758905079593239296551160842802696051108615045991199938839) (22763625391897467578843165029346118257771185793783762866830498287391928319204181419359943216668722879806606476103435564123873261638796792894942806134805506293760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G020082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G020082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G020082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G020082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((147848776607 : Int) * 1099511627776 - (1182790212855 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G020082F03LogUp - q11EdgeS003G020082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1182790212855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1182790212855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1182790212855 : Int) = (1 : Int) * 1099511627776 * (1182790212855 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G020082F03LogUp - q11EdgeS003G020082F03LogDown) / q11EdgeS003G020082F03LogDown) = N3.frac (1) (1182790212855) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (30325440953537601769694333895486869754570131276365181129472966614422778672974749608275755171836498686422979154615225346908471576991389408415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (22763625391897467578843165029346118257771185793783762866830498287391928319204181419359943216668722879806606476103435564123873261638796792894942806134805506293760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5258397465528315010712771121778953317545143918364049222237845104387535441736165907872146883050474985235326095979893615312614723438562059158731788217140071953858560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2214064323750031447123014479830069832751153308266309583376453466358910858509253797482115942820190253634146973247574251347356515650117660904 : Int) * 22763625391897467578843165029346118257771185793783762866830498287391928319204181419359943216668722879806606476103435564123873261638796792894942806134805506293760 - (9266876848107418238262470566382426180107401154396034816945939752170588414362175899097758905079593239296551160842802696051108615045991199938839 : Int) * 30325440953537601769694333895486869754570131276365181129472966614422778672974749608275755171836498686422979154615225346908471576991389408415) * (5258397465528315010712771121778953317545143918364049222237845104387535441736165907872146883050474985235326095979893615312614723438562059158731788217140071953858560 : Int) = (383916271699445317547746436368324778638972285652932764118183857257999930221044746869741529177100381696418874610284630435783376370459221300768792336575239693098047 : Int) * 30325440953537601769694333895486869754570131276365181129472966614422778672974749608275755171836498686422979154615225346908471576991389408415 * 22763625391897467578843165029346118257771185793783762866830498287391928319204181419359943216668722879806606476103435564123873261638796792894942806134805506293760 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogP6) / ((1 : Rat) - (q11EdgeS003G020082F03LogY ^ 2))))) = N3.frac (383916271699445317547746436368324778638972285652932764118183857257999930221044746869741529177100381696418874610284630435783376370459221300768792336575239693098047) (5258397465528315010712771121778953317545143918364049222237845104387535441736165907872146883050474985235326095979893615312614723438562059158731788217140071953858560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G020082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5258397465528315010712771121778953317545143918364049222237845104387535441736165907872146883050474985235326095979893615312614723438562059158731788217140071953858560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (100295972166601467336898252902583185530569914214402183956868078315497120699618642957156121884355067925173303527448532396557135075350991423773418201773454131200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((383916271699445317547746436368324778638972285652932764118183857257999930221044746869741529177100381696418874610284630435783376370459221300768792336575239693098047 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 5258397465528315010712771121778953317545143918364049222237845104387535441736165907872146883050474985235326095979893615312614723438562059158731788217140071953858560) * (100295972166601467336898252902583185530569914214402183956868078315497120699618642957156121884355067925173303527448532396557135075350991423773418201773454131200000000000000000000 : Int) = (354921973403396875306091053044165737784755104990958380778612682822190683248260865176074782689129124881883814160093564950318962048432908947004068780095638880633733058537843239427 : Int) * 5258397465528315010712771121778953317545143918364049222237845104387535441736165907872146883050474985235326095979893615312614723438562059158731788217140071953858560 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogP6) / ((1 : Rat) - (q11EdgeS003G020082F03LogY ^ 2))))) + ((q11EdgeS003G020082F03LogK : Rat) * L2.lo)) = N3.frac (354921973403396875306091053044165737784755104990958380778612682822190683248260865176074782689129124881883814160093564950318962048432908947004068780095638880633733058537843239427) (100295972166601467336898252902583185530569914214402183956868078315497120699618642957156121884355067925173303527448532396557135075350991423773418201773454131200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (30325440953537601769694333895486869754570131276365181129472966614422778672974749608275755171836498686422979154615225346908471576991389408415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (22763625391897467578843165029346118257771185793783762866830498287391928319204181419359943216668722879806606476103435564123873261638796792894942806134805506293760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1051679493105663002142554224355790663509028783672809844447569020877507088347233181574429376610094997047065219195978723062522944687712411831746357643428014390771712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2214064323750031447123014479830069832751153308266309583376453466358910858509253797482115942820190253634146973247574251347356515650117660904 : Int) * 22763625391897467578843165029346118257771185793783762866830498287391928319204181419359943216668722879806606476103435564123873261638796792894942806134805506293760 + (9266876848107418238262470566382426180107401154396034816945939752170588414362175899097758905079593239296551160842802696051108615045991199938839 : Int) * 30325440953537601769694333895486869754570131276365181129472966614422778672974749608275755171836498686422979154615225346908471576991389408415) * (1051679493105663002142554224355790663509028783672809844447569020877507088347233181574429376610094997047065219195978723062522944687712411831746357643428014390771712 : Int) = (76783254339889064365808708038790400943246737464322731865560638117793603130013782474510675322485129415916697751411341398158002535966813375276194497564634812968333 : Int) * 30325440953537601769694333895486869754570131276365181129472966614422778672974749608275755171836498686422979154615225346908471576991389408415 * 22763625391897467578843165029346118257771185793783762866830498287391928319204181419359943216668722879806606476103435564123873261638796792894942806134805506293760 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogP6) / ((1 : Rat) - (q11EdgeS003G020082F03LogY ^ 2))))) = N3.frac (76783254339889064365808708038790400943246737464322731865560638117793603130013782474510675322485129415916697751411341398158002535966813375276194497564634812968333) (1051679493105663002142554224355790663509028783672809844447569020877507088347233181574429376610094997047065219195978723062522944687712411831746357643428014390771712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1051679493105663002142554224355790663509028783672809844447569020877507088347233181574429376610094997047065219195978723062522944687712411831746357643428014390771712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1182790212855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5258397465528315010712771121778953317545143918364049222237845104387535441736165907872146883050474985235326095979893615312614723438562059158731788217140071953858560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((76783254339889064365808708038790400943246737464322731865560638117793603130013782474510675322485129415916697751411341398158002535966813375276194497564634812968333 : Int) * 1182790212855 + (1 : Int) * 1051679493105663002142554224355790663509028783672809844447569020877507088347233181574429376610094997047065219195978723062522944687712411831746357643428014390771712) * (5258397465528315010712771121778953317545143918364049222237845104387535441736165907872146883050474985235326095979893615312614723438562059158731788217140071953858560 : Int) = (383916271703891078488490087141607988093219129884797966881780029098338135614230471457536769162017819603538368658661695737608986387051718592767910124780809041126337 : Int) * 1051679493105663002142554224355790663509028783672809844447569020877507088347233181574429376610094997047065219195978723062522944687712411831746357643428014390771712 * 1182790212855 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogP6) / ((1 : Rat) - (q11EdgeS003G020082F03LogY ^ 2))))) + ((q11EdgeS003G020082F03LogUp - q11EdgeS003G020082F03LogDown) / q11EdgeS003G020082F03LogDown)) = N3.frac (383916271703891078488490087141607988093219129884797966881780029098338135614230471457536769162017819603538368658661695737608986387051718592767910124780809041126337) (5258397465528315010712771121778953317545143918364049222237845104387535441736165907872146883050474985235326095979893615312614723438562059158731788217140071953858560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G020082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5258397465528315010712771121778953317545143918364049222237845104387535441736165907872146883050474985235326095979893615312614723438562059158731788217140071953858560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100295972166601467336898252902583185530569914214402183956868078315497120699618642957156121884355067925173303527448532396557135075350991423773418201773454131200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((383916271703891078488490087141607988093219129884797966881780029098338135614230471457536769162017819603538368658661695737608986387051718592767910124780809041126337 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 5258397465528315010712771121778953317545143918364049222237845104387535441736165907872146883050474985235326095979893615312614723438562059158731788217140071953858560) * (100295972166601467336898252902583185530569914214402183956868078315497120699618642957156121884355067925173303527448532396557135075350991423773418201773454131200000000000000000000 : Int) = (354921973403481671467113919066293362000983794181646704168644914943317973048988231625616502453716494179797942052847727552324009665324616660485250714555294254089199308787433166333 : Int) * 5258397465528315010712771121778953317545143918364049222237845104387535441736165907872146883050474985235326095979893615312614723438562059158731788217140071953858560 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogP6) / ((1 : Rat) - (q11EdgeS003G020082F03LogY ^ 2))))) + ((q11EdgeS003G020082F03LogUp - q11EdgeS003G020082F03LogDown) / q11EdgeS003G020082F03LogDown)) + ((q11EdgeS003G020082F03LogK : Rat) * L2.hi)) = N3.frac (354921973403481671467113919066293362000983794181646704168644914943317973048988231625616502453716494179797942052847727552324009665324616660485250714555294254089199308787433166333) (100295972166601467336898252902583185530569914214402183956868078315497120699618642957156121884355067925173303527448532396557135075350991423773418201773454131200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (100295972166601467336898252902583185530569914214402183956868078315497120699618642957156121884355067925173303527448532396557135075350991423773418201773454131200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3890892408540 : Int) * 100295972166601467336898252902583185530569914214402183956868078315497120699618642957156121884355067925173303527448532396557135075350991423773418201773454131200000000000000000000 ≤ (354921973403396875306091053044165737784755104990958380778612682822190683248260865176074782689129124881883814160093564950318962048432908947004068780095638880633733058537843239427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70291662790089131210693634899222489597935519987076464839333746182647435768566057405737094797600781649255641659572835216701659524598820571027850624289237200407114678697671524352 rfl
  have hInt114 : (354921973403396875306091053044165737784755104990958380778612682822190683248260865176074782689129124881883814160093564950318962048432908947004068780095638880633733058537843239427 : Int) * 1099511627776 < ((3890892408540 : Int)+1) * 100295972166601467336898252902583185530569914214402183956868078315497120699618642957156121884355067925173303527448532396557135075350991423773418201773454131200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30004309376512336126204618003360695932634394227325719117534332132849684931052585551419027086754286275917661867875697179855475550752170852745567577484216930792885321302328475647 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogP6) / ((1 : Rat) - (q11EdgeS003G020082F03LogY ^ 2))))) + ((q11EdgeS003G020082F03LogK : Rat) * L2.lo))) = N3.frac (3890892408540) 1099511627776 := root129_rdn_cert (3890892408540 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (100295972166601467336898252902583185530569914214402183956868078315497120699618642957156121884355067925173303527448532396557135075350991423773418201773454131200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3890892408542 : Int)-1) * 100295972166601467336898252902583185530569914214402183956868078315497120699618642957156121884355067925173303527448532396557135075350991423773418201773454131200000000000000000000 < (354921973403481671467113919066293362000983794181646704168644914943317973048988231625616502453716494179797942052847727552324009665324616660485250714555294254089199308787433166333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63230055658894889020101518797881551991860118223308353489805276760179668794213482032470910632454754553656416462477849437135706015357197449394659090520661726164701487606590865407 rfl
  have hInt118 : (354921973403481671467113919066293362000983794181646704168644914943317973048988231625616502453716494179797942052847727552324009665324616660485250714555294254089199308787433166333 : Int) * 1099511627776 ≤ (3890892408542 : Int) * 100295972166601467336898252902583185530569914214402183956868078315497120699618642957156121884355067925173303527448532396557135075350991423773418201773454131200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37065916507706578316796734104701633538709795991093830467062801555317451905405160924685211251900313371516887064970682959421429059993793974378759111252792405035298512393409134592 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogP6) / ((1 : Rat) - (q11EdgeS003G020082F03LogY ^ 2))))) + ((q11EdgeS003G020082F03LogUp - q11EdgeS003G020082F03LogDown) / q11EdgeS003G020082F03LogDown)) + ((q11EdgeS003G020082F03LogK : Rat) * L2.hi))) = N3.frac (3890892408542) 1099511627776 := root129_rup_cert (3890892408542 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G020082F03LogPositive.lo = N3.frac (972723102135) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G020082F03LogPositive.hi = N3.frac (1945446204271) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3890892408540 : Int) * 274877906944 = (972723102135 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogP6) / ((1 : Rat) - (q11EdgeS003G020082F03LogY ^ 2))))) + ((q11EdgeS003G020082F03LogK : Rat) * L2.lo))) = q11EdgeS003G020082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3890892408542 : Int) * 549755813888 = (1945446204271 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082F03LogY * q11EdgeS003G020082F03LogP6) / ((1 : Rat) - (q11EdgeS003G020082F03LogY ^ 2))))) + ((q11EdgeS003G020082F03LogUp - q11EdgeS003G020082F03LogDown) / q11EdgeS003G020082F03LogDown)) + ((q11EdgeS003G020082F03LogK : Rat) * L2.hi))) = q11EdgeS003G020082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G020082F03LogValue : QI := ⟨((972723102135 : Rat) / 274877906944), ((1945446204271 : Rat) / 549755813888)⟩
theorem q11EdgeS003G020082F03LogValue_exact : logI q11EdgeS003G020082F03LogArgument = q11EdgeS003G020082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G020082F03LogArgument q11EdgeS003G020082F03LogK q11EdgeS003G020082F03LogPositive q11EdgeS003G020082F03LogValue q11EdgeS003G020082F03LogK_exact q11EdgeS003G020082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F03LogArgument = N3.frac (55836472134498268298226014144406551456304361) (1622034535864611819557033574258384025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1622034535864611819557033574258384025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1622034535864611819557033574258384024999999 rfl
  have hInt7 : (0 : Int) * 1622034535864611819557033574258384025000000 < (55836472134498268298226014144406551456304361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55836472134498268298226014144406551456304360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G020082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082F03LogPositive.lo = N3.frac (972723102135) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G020082F03LogPositive.hi = N3.frac (1945446204271) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G020082F03LogValue.lo = N3.frac (972723102135) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G020082F03LogValue.hi = N3.frac (1945446204271) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (972723102135 : Int) * 274877906944 = (972723102135 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G020082F03LogPositive.lo = q11EdgeS003G020082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1945446204271 : Int) * 549755813888 = (1945446204271 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G020082F03LogPositive.hi = q11EdgeS003G020082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G020082F03AtanMagnitude : Rat := ((7462025790117644164269 : Rat) / 393247049725000000000)
def q11EdgeS003G020082F03AtanReduced : Rat := ((393247049725000000000 : Rat) / 7462025790117644164269)
def q11EdgeS003G020082F03AtanRatio : Rat := ((393247049725000000000 : Rat) / 7462025790117644164269)
def q11EdgeS003G020082F03AtanDown : Rat := ((57944010905 : Rat) / 1099511627776)
def q11EdgeS003G020082F03AtanUp : Rat := ((28972005453 : Rat) / 549755813888)
def q11EdgeS003G020082F03AtanIndex : Nat := 0
theorem q11EdgeS003G020082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G020082F03AtanArgument = q11EdgeS003G020082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G020082F03AtanArgument = N3.frac (7462025790117644164269) (393247049725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (0 : Int) * 393247049725000000000 ≤ (7462025790117644164269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7462025790117644164269 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G020082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G020082F03AtanMagnitude = N3.frac (7462025790117644164269) (393247049725000000000) := rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7462025790117644164269 : Int) * 393247049725000000000 = (7462025790117644164269 : Int) * 393247049725000000000 := rfl
  have hBridge11 : q11EdgeS003G020082F03AtanArgument = q11EdgeS003G020082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G020082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G020082F03AtanMagnitude = q11EdgeS003G020082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G020082F03AtanMagnitude = N3.frac (7462025790117644164269) (393247049725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (1 : Int) * 393247049725000000000 < (7462025790117644164269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7068778740392644164268 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G020082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7462025790117644164269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7462025790117644164269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 393247049725000000000 * (7462025790117644164269 : Int) = (393247049725000000000 : Int) * 1 * (7462025790117644164269 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G020082F03AtanMagnitude) = N3.frac (393247049725000000000) (7462025790117644164269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G020082F03AtanReduced = N3.frac (393247049725000000000) (7462025790117644164269) := rfl
  have hInt14 : (7462025790117644164269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7462025790117644164269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (393247049725000000000 : Int) * 7462025790117644164269 = (393247049725000000000 : Int) * 7462025790117644164269 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G020082F03AtanMagnitude) = q11EdgeS003G020082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G020082F03AtanIndex_exact : atIdx q11EdgeS003G020082F03AtanReduced = q11EdgeS003G020082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G020082F03AtanReduced = N3.frac (393247049725000000000) (7462025790117644164269) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7462025790117644164269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7462025790117644164268 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (393247049725000000000 : Int) * 8 < (1 : Int) * 7462025790117644164269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4316049392317644164268 rfl
  have hBridge13 : q11EdgeS003G020082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G020082F03AtanIndex]
theorem q11EdgeS003G020082F03AtanRatio_exact : (q11EdgeS003G020082F03AtanReduced - (q11EdgeS003G020082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G020082F03AtanReduced * ((q11EdgeS003G020082F03AtanIndex : Rat) / 4)) = q11EdgeS003G020082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G020082F03AtanReduced = N3.frac (393247049725000000000) (7462025790117644164269) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G020082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G020082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G020082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G020082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7462025790117644164269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7462025790117644164269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((393247049725000000000 : Int) * 1 - (0 : Int) * 7462025790117644164269) * (7462025790117644164269 : Int) = (393247049725000000000 : Int) * 7462025790117644164269 * 1 := rfl
  have hBridge16 : (q11EdgeS003G020082F03AtanReduced - ((q11EdgeS003G020082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (393247049725000000000) (7462025790117644164269) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7462025790117644164269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (393247049725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7462025790117644164269 * 1 := rfl
  have hBridge22 : (q11EdgeS003G020082F03AtanReduced * ((q11EdgeS003G020082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G020082F03AtanReduced * ((q11EdgeS003G020082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7462025790117644164269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7462025790117644164269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (393247049725000000000 : Int) * 1 * (7462025790117644164269 : Int) = (393247049725000000000 : Int) * 7462025790117644164269 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082F03AtanReduced - ((q11EdgeS003G020082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082F03AtanReduced * ((q11EdgeS003G020082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (393247049725000000000) (7462025790117644164269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G020082F03AtanRatio = N3.frac (393247049725000000000) (7462025790117644164269) := rfl
  have hInt35 : (7462025790117644164269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7462025790117644164269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (393247049725000000000 : Int) * 7462025790117644164269 = (393247049725000000000 : Int) * 7462025790117644164269 := rfl
  have hBridge38 : ((q11EdgeS003G020082F03AtanReduced - ((q11EdgeS003G020082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082F03AtanReduced * ((q11EdgeS003G020082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G020082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G020082F03AtanDown_exact : rdn q11EdgeS003G020082F03AtanRatio = q11EdgeS003G020082F03AtanDown := by
  have hBridge1 : q11EdgeS003G020082F03AtanRatio = N3.frac (393247049725000000000) (7462025790117644164269) := rfl
  have hInt2 : 0 < (7462025790117644164269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (57944010905 : Int) * 7462025790117644164269 ≤ (393247049725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5276348474287452646555 rfl
  have hInt4 : (393247049725000000000 : Int) * 1099511627776 < ((57944010905 : Int)+1) * 7462025790117644164269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2185677315830191517713 rfl
  have hBridge5 : (rdn q11EdgeS003G020082F03AtanRatio) = N3.frac (57944010905) 1099511627776 := root129_rdn_cert (57944010905 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082F03AtanDown = N3.frac (57944010905) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57944010905 : Int) * 1099511627776 = (57944010905 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G020082F03AtanRatio) = q11EdgeS003G020082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G020082F03AtanUp_exact : rup q11EdgeS003G020082F03AtanRatio = q11EdgeS003G020082F03AtanUp := by
  have hBridge1 : q11EdgeS003G020082F03AtanRatio = N3.frac (393247049725000000000) (7462025790117644164269) := rfl
  have hInt2 : 0 < (7462025790117644164269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((57944010906 : Int)-1) * 7462025790117644164269 < (393247049725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5276348474287452646554 rfl
  have hInt4 : (393247049725000000000 : Int) * 1099511627776 ≤ (57944010906 : Int) * 7462025790117644164269 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2185677315830191517714 rfl
  have hBridge5 : (rup q11EdgeS003G020082F03AtanRatio) = N3.frac (57944010906) 1099511627776 := root129_rup_cert (57944010906 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082F03AtanUp = N3.frac (28972005453) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57944010906 : Int) * 549755813888 = (28972005453 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G020082F03AtanRatio) = q11EdgeS003G020082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G020082F03AtanH0 : Rat := ((162531389299537948159107667361558723861423354618142513562874961255303728545883944173371935438529851947881013070447613634163 : Rat) / (63 * 2 ^ 400))
def q11EdgeS003G020082F03AtanH1 : Rat := ((44781129943888163439944333802346962684714279007801203485727070569316930872016050165848079319292381 : Rat) / (63 * 2 ^ 320))
def q11EdgeS003G020082F03AtanH2 : Rat := ((111091025798041539048942152754190603982776133399552022120556632455640927263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS003G020082F03AtanH3 : Rat := ((13125166448578675872605376070688006375191672906109 : Rat) / (63 * 2 ^ 160))
def q11EdgeS003G020082F03AtanH4 : Rat := ((1206178767287553826499701 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G020082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082F03AtanP1 : Rat := ((3357508399758758919025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G020082F03AtanP2 : Rat := ((11272862654450622088460911879149986506950625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G020082F03AtanP3 : Rat := ((37848731051644783474790678738524342101213020513656566874048140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G020082F03AtanP4 : Rat := ((127077432426107525540360055989118562208560804899126906067319014210215999881436187890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G020082F03AtanP5 : Rat := ((426663546790432099138971730734997000313638969574948747814153105037132260308077111207113580947782419931640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G020082F03AtanP6 : Rat := ((1432526442219740037248379021921666695455368167296190171299354916845344912432044984734852378955000068915364628205339630019775390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G020082F03AtanH6_exact : hsum (-q11EdgeS003G020082F03AtanDown ^ 2) 6 0 = q11EdgeS003G020082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G020082F03AtanDown = N3.frac (57944010905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57944010905 : Int) * (57944010905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3357508399758758919025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F03AtanDown ^ 2) = (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) := pow_two q11EdgeS003G020082F03AtanDown
  have hBridge8 : (q11EdgeS003G020082F03AtanDown ^ 2) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F03AtanDown ^ 2)) = N3.frac (-3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G020082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G020082F03AtanH5_exact : hsum (-q11EdgeS003G020082F03AtanDown ^ 2) 5 1 = q11EdgeS003G020082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G020082F03AtanDown = N3.frac (57944010905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57944010905 : Int) * (57944010905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3357508399758758919025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F03AtanDown ^ 2) = (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) := pow_two q11EdgeS003G020082F03AtanDown
  have hBridge8 : (q11EdgeS003G020082F03AtanDown ^ 2) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F03AtanDown ^ 2)) = N3.frac (-3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3357508399758758919025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F03AtanDown ^ 2)) * q11EdgeS003G020082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082F03AtanDown ^ 2)) * q11EdgeS003G020082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082F03AtanDown ^ 2)) * q11EdgeS003G020082F03AtanH6)) = q11EdgeS003G020082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F03AtanDown ^ 2) 5 0 q11EdgeS003G020082F03AtanH6 q11EdgeS003G020082F03AtanH5 q11EdgeS003G020082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9dcd4b7a6b82b0b3 : q11EdgeS003G020082F03AtanH4 = N3.frac (1206178767287553826499701) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G020082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F03AtanH4_exact : hsum (-q11EdgeS003G020082F03AtanDown ^ 2) 4 2 = q11EdgeS003G020082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G020082F03AtanDown = N3.frac (57944010905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57944010905 : Int) * (57944010905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3357508399758758919025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F03AtanDown ^ 2) = (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) := pow_two q11EdgeS003G020082F03AtanDown
  have hBridge8 : (q11EdgeS003G020082F03AtanDown ^ 2) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F03AtanDown ^ 2)) = N3.frac (-3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F03AtanH4 = N3.frac (1206178767287553826499701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9dcd4b7a6b82b0b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-3357508399758758919025 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-305228036341705356275 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F03AtanDown ^ 2)) * q11EdgeS003G020082F03AtanH5) = N3.frac (-305228036341705356275) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-305228036341705356275 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1206178767287553826499701 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082F03AtanDown ^ 2)) * q11EdgeS003G020082F03AtanH5)) = N3.frac (1206178767287553826499701) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1206178767287553826499701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1206178767287553826499701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082F03AtanDown ^ 2)) * q11EdgeS003G020082F03AtanH5)) = q11EdgeS003G020082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F03AtanDown ^ 2) 4 1 q11EdgeS003G020082F03AtanH5 q11EdgeS003G020082F03AtanH4 q11EdgeS003G020082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c0ee1307ace70e9f : q11EdgeS003G020082F03AtanH3 = N3.frac (13125166448578675872605376070688006375191672906109) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G020082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F03AtanH3_exact : hsum (-q11EdgeS003G020082F03AtanDown ^ 2) 3 3 = q11EdgeS003G020082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G020082F03AtanDown = N3.frac (57944010905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57944010905 : Int) * (57944010905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3357508399758758919025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F03AtanDown ^ 2) = (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) := pow_two q11EdgeS003G020082F03AtanDown
  have hBridge8 : (q11EdgeS003G020082F03AtanDown ^ 2) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F03AtanDown ^ 2)) = N3.frac (-3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F03AtanH3 = N3.frac (13125166448578675872605376070688006375191672906109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c0ee1307ace70e9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F03AtanH4 = N3.frac (1206178767287553826499701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9dcd4b7a6b82b0b3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-3357508399758758919025 : Int) * (1206178767287553826499701 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-4049755342778627318255346251220114530245711525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F03AtanDown ^ 2)) * q11EdgeS003G020082F03AtanH4) = N3.frac (-4049755342778627318255346251220114530245711525) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-4049755342778627318255346251220114530245711525 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13125166448578675872605376070688006375191672906109 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082F03AtanDown ^ 2)) * q11EdgeS003G020082F03AtanH4)) = N3.frac (13125166448578675872605376070688006375191672906109) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13125166448578675872605376070688006375191672906109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13125166448578675872605376070688006375191672906109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082F03AtanDown ^ 2)) * q11EdgeS003G020082F03AtanH4)) = q11EdgeS003G020082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F03AtanDown ^ 2) 3 2 q11EdgeS003G020082F03AtanH4 q11EdgeS003G020082F03AtanH3 q11EdgeS003G020082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d4dc2a14a3eafbf3 : q11EdgeS003G020082F03AtanH2 = N3.frac (111091025798041539048942152754190603982776133399552022120556632455640927263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G020082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F03AtanH2_exact : hsum (-q11EdgeS003G020082F03AtanDown ^ 2) 2 4 = q11EdgeS003G020082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G020082F03AtanDown = N3.frac (57944010905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57944010905 : Int) * (57944010905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3357508399758758919025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F03AtanDown ^ 2) = (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) := pow_two q11EdgeS003G020082F03AtanDown
  have hBridge8 : (q11EdgeS003G020082F03AtanDown ^ 2) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F03AtanDown ^ 2)) = N3.frac (-3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F03AtanH2 = N3.frac (111091025798041539048942152754190603982776133399552022120556632455640927263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d4dc2a14a3eafbf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F03AtanH3 = N3.frac (13125166448578675872605376070688006375191672906109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c0ee1307ace70e9f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-3357508399758758919025 : Int) * (13125166448578675872605376070688006375191672906109 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-44067856599334742961117958522652502871070420722394448220911645158823725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F03AtanDown ^ 2)) * q11EdgeS003G020082F03AtanH3) = N3.frac (-44067856599334742961117958522652502871070420722394448220911645158823725) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-44067856599334742961117958522652502871070420722394448220911645158823725 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111091025798041539048942152754190603982776133399552022120556632455640927263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082F03AtanDown ^ 2)) * q11EdgeS003G020082F03AtanH3)) = N3.frac (111091025798041539048942152754190603982776133399552022120556632455640927263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111091025798041539048942152754190603982776133399552022120556632455640927263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111091025798041539048942152754190603982776133399552022120556632455640927263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082F03AtanDown ^ 2)) * q11EdgeS003G020082F03AtanH3)) = q11EdgeS003G020082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F03AtanDown ^ 2) 2 3 q11EdgeS003G020082F03AtanH3 q11EdgeS003G020082F03AtanH2 q11EdgeS003G020082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_96ac2b8ce846bc53 : q11EdgeS003G020082F03AtanH1 = N3.frac (44781129943888163439944333802346962684714279007801203485727070569316930872016050165848079319292381) (((63 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G020082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F03AtanH1_exact : hsum (-q11EdgeS003G020082F03AtanDown ^ 2) 1 5 = q11EdgeS003G020082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G020082F03AtanDown = N3.frac (57944010905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57944010905 : Int) * (57944010905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3357508399758758919025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F03AtanDown ^ 2) = (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) := pow_two q11EdgeS003G020082F03AtanDown
  have hBridge8 : (q11EdgeS003G020082F03AtanDown ^ 2) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F03AtanDown ^ 2)) = N3.frac (-3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F03AtanH1 = N3.frac (44781129943888163439944333802346962684714279007801203485727070569316930872016050165848079319292381) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_96ac2b8ce846bc53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F03AtanH2 = N3.frac (111091025798041539048942152754190603982776133399552022120556632455640927263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d4dc2a14a3eafbf3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-3357508399758758919025 : Int) * (111091025798041539048942152754190603982776133399552022120556632455640927263 : Int) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (-74597810450948290351122027213631721942515961688504683160803194949683369377401384634124506375715 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F03AtanDown ^ 2)) * q11EdgeS003G020082F03AtanH2) = N3.frac (-74597810450948290351122027213631721942515961688504683160803194949683369377401384634124506375715) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 320 : Nat) : Int) + (-74597810450948290351122027213631721942515961688504683160803194949683369377401384634124506375715 : Int) * 3) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (44781129943888163439944333802346962684714279007801203485727070569316930872016050165848079319292381 : Int) * 3 * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082F03AtanDown ^ 2)) * q11EdgeS003G020082F03AtanH2)) = N3.frac (44781129943888163439944333802346962684714279007801203485727070569316930872016050165848079319292381) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (44781129943888163439944333802346962684714279007801203485727070569316930872016050165848079319292381 : Int) * ((63 * 2 ^ 320 : Nat) : Int) = (44781129943888163439944333802346962684714279007801203485727070569316930872016050165848079319292381 : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082F03AtanDown ^ 2)) * q11EdgeS003G020082F03AtanH2)) = q11EdgeS003G020082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F03AtanDown ^ 2) 1 4 q11EdgeS003G020082F03AtanH2 q11EdgeS003G020082F03AtanH1 q11EdgeS003G020082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d9b54691a2f59a0b : q11EdgeS003G020082F03AtanH0 = N3.frac (162531389299537948159107667361558723861423354618142513562874961255303728545883944173371935438529851947881013070447613634163) (((63 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G020082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F03AtanH0_exact : hsum (-q11EdgeS003G020082F03AtanDown ^ 2) 0 6 = q11EdgeS003G020082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G020082F03AtanDown = N3.frac (57944010905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57944010905 : Int) * (57944010905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3357508399758758919025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F03AtanDown ^ 2) = (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) := pow_two q11EdgeS003G020082F03AtanDown
  have hBridge8 : (q11EdgeS003G020082F03AtanDown ^ 2) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F03AtanDown ^ 2)) = N3.frac (-3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F03AtanH0 = N3.frac (162531389299537948159107667361558723861423354618142513562874961255303728545883944173371935438529851947881013070447613634163) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9b54691a2f59a0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F03AtanH1 = N3.frac (44781129943888163439944333802346962684714279007801203485727070569316930872016050165848079319292381) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_96ac2b8ce846bc53
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-3357508399758758919025 : Int) * (44781129943888163439944333802346962684714279007801203485727070569316930872016050165848079319292381 : Int) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (-150353019937292989215240474631024221348110330098567745456578206757071641177051088295721818118831432580886763835478448525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F03AtanDown ^ 2)) * q11EdgeS003G020082F03AtanH1) = N3.frac (-150353019937292989215240474631024221348110330098567745456578206757071641177051088295721818118831432580886763835478448525) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 400 : Nat) : Int) + (-150353019937292989215240474631024221348110330098567745456578206757071641177051088295721818118831432580886763835478448525 : Int) * 1) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (162531389299537948159107667361558723861423354618142513562874961255303728545883944173371935438529851947881013070447613634163 : Int) * 1 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082F03AtanDown ^ 2)) * q11EdgeS003G020082F03AtanH1)) = N3.frac (162531389299537948159107667361558723861423354618142513562874961255303728545883944173371935438529851947881013070447613634163) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (162531389299537948159107667361558723861423354618142513562874961255303728545883944173371935438529851947881013070447613634163 : Int) * ((63 * 2 ^ 400 : Nat) : Int) = (162531389299537948159107667361558723861423354618142513562874961255303728545883944173371935438529851947881013070447613634163 : Int) * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082F03AtanDown ^ 2)) * q11EdgeS003G020082F03AtanH1)) = q11EdgeS003G020082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F03AtanDown ^ 2) 0 5 q11EdgeS003G020082F03AtanH1 q11EdgeS003G020082F03AtanH0 q11EdgeS003G020082F03AtanH1_exact hBridge33
theorem q11EdgeS003G020082F03AtanP0_exact : (q11EdgeS003G020082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G020082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G020082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_14e9c1c9434f777e : q11EdgeS003G020082F03AtanP1 = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G020082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F03AtanP1_exact : (q11EdgeS003G020082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G020082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G020082F03AtanP1 = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_14e9c1c9434f777e
  have hBridge2 : q11EdgeS003G020082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082F03AtanDown = N3.frac (57944010905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57944010905 : Int) * (57944010905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3357508399758758919025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F03AtanDown ^ 2) = (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) := pow_two q11EdgeS003G020082F03AtanDown
  have hBridge10 : (q11EdgeS003G020082F03AtanDown ^ 2) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3357508399758758919025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3357508399758758919025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F03AtanP0 * (q11EdgeS003G020082F03AtanDown ^ 2)) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3357508399758758919025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3357508399758758919025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F03AtanP0 * (q11EdgeS003G020082F03AtanDown ^ 2)) = q11EdgeS003G020082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F03AtanDown ^ 2) 0 q11EdgeS003G020082F03AtanP0 q11EdgeS003G020082F03AtanP1 q11EdgeS003G020082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5120006e4dec6905 : q11EdgeS003G020082F03AtanP2 = N3.frac (11272862654450622088460911879149986506950625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G020082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F03AtanP2_exact : (q11EdgeS003G020082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G020082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G020082F03AtanP2 = N3.frac (11272862654450622088460911879149986506950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5120006e4dec6905
  have hBridge2 : q11EdgeS003G020082F03AtanP1 = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_14e9c1c9434f777e
  have hBridge3 : q11EdgeS003G020082F03AtanDown = N3.frac (57944010905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57944010905 : Int) * (57944010905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3357508399758758919025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F03AtanDown ^ 2) = (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) := pow_two q11EdgeS003G020082F03AtanDown
  have hBridge10 : (q11EdgeS003G020082F03AtanDown ^ 2) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3357508399758758919025 : Int) * (3357508399758758919025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11272862654450622088460911879149986506950625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F03AtanP1 * (q11EdgeS003G020082F03AtanDown ^ 2)) = N3.frac (11272862654450622088460911879149986506950625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11272862654450622088460911879149986506950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11272862654450622088460911879149986506950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F03AtanP1 * (q11EdgeS003G020082F03AtanDown ^ 2)) = q11EdgeS003G020082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F03AtanDown ^ 2) 1 q11EdgeS003G020082F03AtanP1 q11EdgeS003G020082F03AtanP2 q11EdgeS003G020082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8faf1bf83f562816 : q11EdgeS003G020082F03AtanP3 = N3.frac (37848731051644783474790678738524342101213020513656566874048140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G020082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F03AtanP3_exact : (q11EdgeS003G020082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G020082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G020082F03AtanP3 = N3.frac (37848731051644783474790678738524342101213020513656566874048140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8faf1bf83f562816
  have hBridge2 : q11EdgeS003G020082F03AtanP2 = N3.frac (11272862654450622088460911879149986506950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5120006e4dec6905
  have hBridge3 : q11EdgeS003G020082F03AtanDown = N3.frac (57944010905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57944010905 : Int) * (57944010905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3357508399758758919025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F03AtanDown ^ 2) = (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) := pow_two q11EdgeS003G020082F03AtanDown
  have hBridge10 : (q11EdgeS003G020082F03AtanDown ^ 2) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11272862654450622088460911879149986506950625 : Int) * (3357508399758758919025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (37848731051644783474790678738524342101213020513656566874048140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F03AtanP2 * (q11EdgeS003G020082F03AtanDown ^ 2)) = N3.frac (37848731051644783474790678738524342101213020513656566874048140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37848731051644783474790678738524342101213020513656566874048140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (37848731051644783474790678738524342101213020513656566874048140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F03AtanP2 * (q11EdgeS003G020082F03AtanDown ^ 2)) = q11EdgeS003G020082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F03AtanDown ^ 2) 2 q11EdgeS003G020082F03AtanP2 q11EdgeS003G020082F03AtanP3 q11EdgeS003G020082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_59d70ea33f53efdd : q11EdgeS003G020082F03AtanP4 = N3.frac (127077432426107525540360055989118562208560804899126906067319014210215999881436187890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G020082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F03AtanP4_exact : (q11EdgeS003G020082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G020082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G020082F03AtanP4 = N3.frac (127077432426107525540360055989118562208560804899126906067319014210215999881436187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_59d70ea33f53efdd
  have hBridge2 : q11EdgeS003G020082F03AtanP3 = N3.frac (37848731051644783474790678738524342101213020513656566874048140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8faf1bf83f562816
  have hBridge3 : q11EdgeS003G020082F03AtanDown = N3.frac (57944010905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57944010905 : Int) * (57944010905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3357508399758758919025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F03AtanDown ^ 2) = (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) := pow_two q11EdgeS003G020082F03AtanDown
  have hBridge10 : (q11EdgeS003G020082F03AtanDown ^ 2) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37848731051644783474790678738524342101213020513656566874048140625 : Int) * (3357508399758758919025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (127077432426107525540360055989118562208560804899126906067319014210215999881436187890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F03AtanP3 * (q11EdgeS003G020082F03AtanDown ^ 2)) = N3.frac (127077432426107525540360055989118562208560804899126906067319014210215999881436187890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127077432426107525540360055989118562208560804899126906067319014210215999881436187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (127077432426107525540360055989118562208560804899126906067319014210215999881436187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F03AtanP3 * (q11EdgeS003G020082F03AtanDown ^ 2)) = q11EdgeS003G020082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F03AtanDown ^ 2) 3 q11EdgeS003G020082F03AtanP3 q11EdgeS003G020082F03AtanP4 q11EdgeS003G020082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_064e1df066d8fbcf : q11EdgeS003G020082F03AtanP5 = N3.frac (426663546790432099138971730734997000313638969574948747814153105037132260308077111207113580947782419931640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G020082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F03AtanP5_exact : (q11EdgeS003G020082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G020082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G020082F03AtanP5 = N3.frac (426663546790432099138971730734997000313638969574948747814153105037132260308077111207113580947782419931640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_064e1df066d8fbcf
  have hBridge2 : q11EdgeS003G020082F03AtanP4 = N3.frac (127077432426107525540360055989118562208560804899126906067319014210215999881436187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_59d70ea33f53efdd
  have hBridge3 : q11EdgeS003G020082F03AtanDown = N3.frac (57944010905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57944010905 : Int) * (57944010905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3357508399758758919025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F03AtanDown ^ 2) = (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) := pow_two q11EdgeS003G020082F03AtanDown
  have hBridge10 : (q11EdgeS003G020082F03AtanDown ^ 2) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127077432426107525540360055989118562208560804899126906067319014210215999881436187890625 : Int) * (3357508399758758919025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (426663546790432099138971730734997000313638969574948747814153105037132260308077111207113580947782419931640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F03AtanP4 * (q11EdgeS003G020082F03AtanDown ^ 2)) = N3.frac (426663546790432099138971730734997000313638969574948747814153105037132260308077111207113580947782419931640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (426663546790432099138971730734997000313638969574948747814153105037132260308077111207113580947782419931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (426663546790432099138971730734997000313638969574948747814153105037132260308077111207113580947782419931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F03AtanP4 * (q11EdgeS003G020082F03AtanDown ^ 2)) = q11EdgeS003G020082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F03AtanDown ^ 2) 4 q11EdgeS003G020082F03AtanP4 q11EdgeS003G020082F03AtanP5 q11EdgeS003G020082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1c80cea81d21d797 : q11EdgeS003G020082F03AtanP6 = N3.frac (1432526442219740037248379021921666695455368167296190171299354916845344912432044984734852378955000068915364628205339630019775390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G020082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F03AtanP6_exact : (q11EdgeS003G020082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G020082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G020082F03AtanP6 = N3.frac (1432526442219740037248379021921666695455368167296190171299354916845344912432044984734852378955000068915364628205339630019775390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1c80cea81d21d797
  have hBridge2 : q11EdgeS003G020082F03AtanP5 = N3.frac (426663546790432099138971730734997000313638969574948747814153105037132260308077111207113580947782419931640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_064e1df066d8fbcf
  have hBridge3 : q11EdgeS003G020082F03AtanDown = N3.frac (57944010905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57944010905 : Int) * (57944010905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3357508399758758919025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F03AtanDown ^ 2) = (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanDown) := pow_two q11EdgeS003G020082F03AtanDown
  have hBridge10 : (q11EdgeS003G020082F03AtanDown ^ 2) = N3.frac (3357508399758758919025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (426663546790432099138971730734997000313638969574948747814153105037132260308077111207113580947782419931640625 : Int) * (3357508399758758919025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1432526442219740037248379021921666695455368167296190171299354916845344912432044984734852378955000068915364628205339630019775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F03AtanP5 * (q11EdgeS003G020082F03AtanDown ^ 2)) = N3.frac (1432526442219740037248379021921666695455368167296190171299354916845344912432044984734852378955000068915364628205339630019775390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1432526442219740037248379021921666695455368167296190171299354916845344912432044984734852378955000068915364628205339630019775390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1432526442219740037248379021921666695455368167296190171299354916845344912432044984734852378955000068915364628205339630019775390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F03AtanP5 * (q11EdgeS003G020082F03AtanDown ^ 2)) = q11EdgeS003G020082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F03AtanDown ^ 2) 5 q11EdgeS003G020082F03AtanP5 q11EdgeS003G020082F03AtanP6 q11EdgeS003G020082F03AtanP5_exact hBridge19
def q11EdgeS003G020082F03AtanSeries : QI := ⟨((148009232643681386503061404643000252328544937079787374100736184242934077220520999452280791420667489860818937600879163107542442049783109113108187913660261149945 : Rat) / (819 * 2 ^ 520)), ((148009232646238109024567503780366890157478250499283897191965840967126490761632733371530438824080288592010379771707340050093455960399713743100380622556093272839 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS003G020082F03AtanShifted : QI := ⟨((148009232643681386503061404643000252328544937079787374100736184242934077220520999452280791420667489860818937600879163107542442049783109113108187913660261149945 : Rat) / (819 * 2 ^ 520)), ((148009232646238109024567503780366890157478250499283897191965840967126490761632733371530438824080288592010379771707340050093455960399713743100380622556093272839 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS003G020082F03AtanPositive : QI := ⟨((407000611959073923790814040463890945374005171421318442393353672299018695239628838392471039107633339140049961276542220307242419538458141259046851962387598742911327417426624937 : Rat) / (78105926513671875 * 2 ^ 520)), ((407000611959317751852448273208726232584503862532464956876194098314990435138963450080315510759799657985599771975536142077707033272530889604118949738736213621670734968517443159 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS003G020082F03AtanValue : QI := ⟨((1669218368037 : Rat) / 1099511627776), ((1669218368039 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_73c12a3f121e75d9 : q11EdgeS003G020082F03AtanSeries.lo = N3.frac (148009232643681386503061404643000252328544937079787374100736184242934077220520999452280791420667489860818937600879163107542442049783109113108187913660261149945) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e3372c07d1c64bc : q11EdgeS003G020082F03AtanSeries.hi = N3.frac (148009232646238109024567503780366890157478250499283897191965840967126490761632733371530438824080288592010379771707340050093455960399713743100380622556093272839) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F03AtanSeries_exact : atser q11EdgeS003G020082F03AtanRatio = q11EdgeS003G020082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G020082F03AtanRatio q11EdgeS003G020082F03AtanDown q11EdgeS003G020082F03AtanUp q11EdgeS003G020082F03AtanH0 q11EdgeS003G020082F03AtanP6 q11EdgeS003G020082F03AtanSeries
    q11EdgeS003G020082F03AtanDown_exact q11EdgeS003G020082F03AtanUp_exact q11EdgeS003G020082F03AtanH0_exact q11EdgeS003G020082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F03AtanDown = N3.frac (57944010905) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G020082F03AtanUp = N3.frac (28972005453) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G020082F03AtanH0 = N3.frac (162531389299537948159107667361558723861423354618142513562874961255303728545883944173371935438529851947881013070447613634163) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9b54691a2f59a0b
  have hBridge7 : q11EdgeS003G020082F03AtanP6 = N3.frac (1432526442219740037248379021921666695455368167296190171299354916845344912432044984734852378955000068915364628205339630019775390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1c80cea81d21d797
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (57944010905 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57944010905 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G020082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (57944010905 : Int) * (162531389299537948159107667361558723861423354618142513562874961255303728545883944173371935438529851947881013070447613634163 : Int) * (((63 * 2 ^ 440 : Nat) : Int) : Int) = (9417720593977227179592659352667271273224198568815331916731337158128771735949859054046274637671129698436052912996464057649167552547515 : Int) * 1099511627776 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanH0) = N3.frac (9417720593977227179592659352667271273224198568815331916731337158128771735949859054046274637671129698436052912996464057649167552547515) (((63 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (57944010905 : Int) * (1432526442219740037248379021921666695455368167296190171299354916845344912432044984734852378955000068915364628205339630019775390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (83006327789681469124585180239802289057241167026600307650723639321152033804448684666926844779733716497507639538781470101094530600025634765625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanP6) = N3.frac (83006327789681469124585180239802289057241167026600307650723639321152033804448684666926844779733716497507639538781470101094530600025634765625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (83006327789681469124585180239802289057241167026600307650723639321152033804448684666926844779733716497507639538781470101094530600025634765625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (83006327789681469124585180239802289057241167026600307650723639321152033804448684666926844779733716497507639538781470101094530600025634765625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanP6) / (13 : Rat)) = N3.frac (83006327789681469124585180239802289057241167026600307650723639321152033804448684666926844779733716497507639538781470101094530600025634765625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((9417720593977227179592659352667271273224198568815331916731337158128771735949859054046274637671129698436052912996464057649167552547515 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (83006327789681469124585180239802289057241167026600307650723639321152033804448684666926844779733716497507639538781470101094530600025634765625 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (148009232643681386503061404643000252328544937079787374100736184242934077220520999452280791420667489860818937600879163107542442049783109113108187913660261149945 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanH0) - ((q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanP6) / (13 : Rat))) = N3.frac (148009232643681386503061404643000252328544937079787374100736184242934077220520999452280791420667489860818937600879163107542442049783109113108187913660261149945) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((9417720593977227179592659352667271273224198568815331916731337158128771735949859054046274637671129698436052912996464057649167552547515 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (83006327789681469124585180239802289057241167026600307650723639321152033804448684666926844779733716497507639538781470101094530600025634765625 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (148009232643681396961858706142865362026277647294875795313123229594572841211699553917437050781201757893601379847327441793505023936248341851019043516890241618695 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanH0) + ((q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanP6) / (13 : Rat))) = N3.frac (148009232643681396961858706142865362026277647294875795313123229594572841211699553917437050781201757893601379847327441793505023936248341851019043516890241618695) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28972005453 : Int) * 1099511627776 - (57944010905 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G020082F03AtanUp - q11EdgeS003G020082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((148009232643681396961858706142865362026277647294875795313123229594572841211699553917437050781201757893601379847327441793505023936248341851019043516890241618695 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 520 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (148009232646238109024567503780366890157478250499283897191965840967126490761632733371530438824080288592010379771707340050093455960399713743100380622556093272839 : Int) * ((819 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanH0) + ((q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G020082F03AtanUp - q11EdgeS003G020082F03AtanDown)) = N3.frac (148009232646238109024567503780366890157478250499283897191965840967126490761632733371530438824080288592010379771707340050093455960399713743100380622556093272839) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G020082F03AtanSeries.lo = N3.frac (148009232643681386503061404643000252328544937079787374100736184242934077220520999452280791420667489860818937600879163107542442049783109113108187913660261149945) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73c12a3f121e75d9
  have hBridge52 : q11EdgeS003G020082F03AtanSeries.hi = N3.frac (148009232646238109024567503780366890157478250499283897191965840967126490761632733371530438824080288592010379771707340050093455960399713743100380622556093272839) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e3372c07d1c64bc
  have hInt53 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (148009232643681386503061404643000252328544937079787374100736184242934077220520999452280791420667489860818937600879163107542442049783109113108187913660261149945 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (148009232643681386503061404643000252328544937079787374100736184242934077220520999452280791420667489860818937600879163107542442049783109113108187913660261149945 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanH0) - ((q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanP6) / (13 : Rat))) = q11EdgeS003G020082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (148009232646238109024567503780366890157478250499283897191965840967126490761632733371530438824080288592010379771707340050093455960399713743100380622556093272839 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (148009232646238109024567503780366890157478250499283897191965840967126490761632733371530438824080288592010379771707340050093455960399713743100380622556093272839 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanH0) + ((q11EdgeS003G020082F03AtanDown * q11EdgeS003G020082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G020082F03AtanUp - q11EdgeS003G020082F03AtanDown)) = q11EdgeS003G020082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fd53947b57a119d8 : q11EdgeS003G020082F03AtanShifted.lo = N3.frac (148009232643681386503061404643000252328544937079787374100736184242934077220520999452280791420667489860818937600879163107542442049783109113108187913660261149945) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2fe8151bfed7b7b8 : q11EdgeS003G020082F03AtanShifted.hi = N3.frac (148009232646238109024567503780366890157478250499283897191965840967126490761632733371530438824080288592010379771707340050093455960399713743100380622556093272839) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F03AtanShifted_exact : atanS q11EdgeS003G020082F03AtanReduced = q11EdgeS003G020082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G020082F03AtanReduced q11EdgeS003G020082F03AtanRatio q11EdgeS003G020082F03AtanIndex q11EdgeS003G020082F03AtanSeries q11EdgeS003G020082F03AtanShifted
    q11EdgeS003G020082F03AtanIndex_exact q11EdgeS003G020082F03AtanRatio_exact q11EdgeS003G020082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F03AtanSeries.lo = N3.frac (148009232643681386503061404643000252328544937079787374100736184242934077220520999452280791420667489860818937600879163107542442049783109113108187913660261149945) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73c12a3f121e75d9
  have hBridge5 : q11EdgeS003G020082F03AtanSeries.hi = N3.frac (148009232646238109024567503780366890157478250499283897191965840967126490761632733371530438824080288592010379771707340050093455960399713743100380622556093272839) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e3372c07d1c64bc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (148009232643681386503061404643000252328544937079787374100736184242934077220520999452280791420667489860818937600879163107542442049783109113108187913660261149945 : Int) * 1) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (148009232643681386503061404643000252328544937079787374100736184242934077220520999452280791420667489860818937600879163107542442049783109113108187913660261149945 : Int) * 1 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G020082F03AtanSeries.lo) = N3.frac (148009232643681386503061404643000252328544937079787374100736184242934077220520999452280791420667489860818937600879163107542442049783109113108187913660261149945) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (148009232646238109024567503780366890157478250499283897191965840967126490761632733371530438824080288592010379771707340050093455960399713743100380622556093272839 : Int) * 1) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (148009232646238109024567503780366890157478250499283897191965840967126490761632733371530438824080288592010379771707340050093455960399713743100380622556093272839 : Int) * 1 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G020082F03AtanSeries.hi) = N3.frac (148009232646238109024567503780366890157478250499283897191965840967126490761632733371530438824080288592010379771707340050093455960399713743100380622556093272839) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G020082F03AtanShifted.lo = N3.frac (148009232643681386503061404643000252328544937079787374100736184242934077220520999452280791420667489860818937600879163107542442049783109113108187913660261149945) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd53947b57a119d8
  have hBridge17 : q11EdgeS003G020082F03AtanShifted.hi = N3.frac (148009232646238109024567503780366890157478250499283897191965840967126490761632733371530438824080288592010379771707340050093455960399713743100380622556093272839) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fe8151bfed7b7b8
  have hInt18 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (148009232643681386503061404643000252328544937079787374100736184242934077220520999452280791420667489860818937600879163107542442049783109113108187913660261149945 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (148009232643681386503061404643000252328544937079787374100736184242934077220520999452280791420667489860818937600879163107542442049783109113108187913660261149945 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G020082F03AtanSeries.lo) = q11EdgeS003G020082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (148009232646238109024567503780366890157478250499283897191965840967126490761632733371530438824080288592010379771707340050093455960399713743100380622556093272839 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (148009232646238109024567503780366890157478250499283897191965840967126490761632733371530438824080288592010379771707340050093455960399713743100380622556093272839 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G020082F03AtanSeries.hi) = q11EdgeS003G020082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G020082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_59e0543ef6ef701f : q11EdgeS003G020082F03AtanPositive.lo = N3.frac (407000611959073923790814040463890945374005171421318442393353672299018695239628838392471039107633339140049961276542220307242419538458141259046851962387598742911327417426624937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c012de925b2a3ba : q11EdgeS003G020082F03AtanPositive.hi = N3.frac (407000611959317751852448273208726232584503862532464956876194098314990435138963450080315510759799657985599771975536142077707033272530889604118949738736213621670734968517443159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F03AtanPositive_exact : atanP q11EdgeS003G020082F03AtanMagnitude = q11EdgeS003G020082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G020082F03AtanMagnitude q11EdgeS003G020082F03AtanReduced q11EdgeS003G020082F03AtanShifted q11EdgeS003G020082F03AtanPositive
    q11EdgeS003G020082F03AtanReduced_exact q11EdgeS003G020082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F03AtanMagnitude = N3.frac (7462025790117644164269) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (1 : Int) * 393247049725000000000 < (7462025790117644164269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7068778740392644164268 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G020082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G020082F03AtanShifted.lo = N3.frac (148009232643681386503061404643000252328544937079787374100736184242934077220520999452280791420667489860818937600879163107542442049783109113108187913660261149945) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd53947b57a119d8
  have hBridge24 : q11EdgeS003G020082F03AtanShifted.hi = N3.frac (148009232646238109024567503780366890157478250499283897191965840967126490761632733371530438824080288592010379771707340050093455960399713743100380622556093272839) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fe8151bfed7b7b8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 520 : Nat) : Int) - (148009232646238109024567503780366890157478250499283897191965840967126490761632733371530438824080288592010379771707340050093455960399713743100380622556093272839 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (407000611959073923790814040463890945374005171421318442393353672299018695239628838392471039107633339140049961276542220307242419538458141259046851962387598742911327417426624937 : Int) * 100000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082F03AtanShifted.hi) = N3.frac (407000611959073923790814040463890945374005171421318442393353672299018695239628838392471039107633339140049961276542220307242419538458141259046851962387598742911327417426624937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 520 : Nat) : Int) - (148009232643681386503061404643000252328544937079787374100736184242934077220520999452280791420667489860818937600879163107542442049783109113108187913660261149945 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (407000611959317751852448273208726232584503862532464956876194098314990435138963450080315510759799657985599771975536142077707033272530889604118949738736213621670734968517443159 : Int) * 200000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082F03AtanShifted.lo) = N3.frac (407000611959317751852448273208726232584503862532464956876194098314990435138963450080315510759799657985599771975536142077707033272530889604118949738736213621670734968517443159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G020082F03AtanPositive.lo = N3.frac (407000611959073923790814040463890945374005171421318442393353672299018695239628838392471039107633339140049961276542220307242419538458141259046851962387598742911327417426624937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59e0543ef6ef701f
  have hBridge46 : q11EdgeS003G020082F03AtanPositive.hi = N3.frac (407000611959317751852448273208726232584503862532464956876194098314990435138963450080315510759799657985599771975536142077707033272530889604118949738736213621670734968517443159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c012de925b2a3ba
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (407000611959073923790814040463890945374005171421318442393353672299018695239628838392471039107633339140049961276542220307242419538458141259046851962387598742911327417426624937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (407000611959073923790814040463890945374005171421318442393353672299018695239628838392471039107633339140049961276542220307242419538458141259046851962387598742911327417426624937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082F03AtanShifted.hi) = q11EdgeS003G020082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (407000611959317751852448273208726232584503862532464956876194098314990435138963450080315510759799657985599771975536142077707033272530889604118949738736213621670734968517443159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (407000611959317751852448273208726232584503862532464956876194098314990435138963450080315510759799657985599771975536142077707033272530889604118949738736213621670734968517443159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082F03AtanShifted.lo) = q11EdgeS003G020082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G020082F03AtanValue_exact : atanI q11EdgeS003G020082F03AtanArgument = q11EdgeS003G020082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G020082F03AtanArgument q11EdgeS003G020082F03AtanMagnitude q11EdgeS003G020082F03AtanPositive q11EdgeS003G020082F03AtanValue
    q11EdgeS003G020082F03AtanMagnitude_exact q11EdgeS003G020082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F03AtanArgument = N3.frac (7462025790117644164269) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (0 : Int) * 393247049725000000000 ≤ (7462025790117644164269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7462025790117644164269 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G020082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082F03AtanPositive.lo = N3.frac (407000611959073923790814040463890945374005171421318442393353672299018695239628838392471039107633339140049961276542220307242419538458141259046851962387598742911327417426624937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59e0543ef6ef701f
  have hBridge10 : q11EdgeS003G020082F03AtanPositive.hi = N3.frac (407000611959317751852448273208726232584503862532464956876194098314990435138963450080315510759799657985599771975536142077707033272530889604118949738736213621670734968517443159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c012de925b2a3ba
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1669218368037 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (407000611959073923790814040463890945374005171421318442393353672299018695239628838392471039107633339140049961276542220307242419538458141259046851962387598742911327417426624937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 72119913911087076824246337703134997020076077598657780465210284883757250523088112643544301646654197933944653187248401405751591337427632195188471799939657163646613522703450112 rfl
  have hInt13 : (407000611959073923790814040463890945374005171421318442393353672299018695239628838392471039107633339140049961276542220307242419538458141259046851962387598742911327417426624937 : Int) * 1099511627776 < ((1669218368037 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 195970776875606942329833898467045373546466905972269225793471278163316107402454733401395518914837352536712966242798768409903301973680381495879134609630237236353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS003G020082F03AtanPositive.lo) = N3.frac (1669218368037) 1099511627776 := root129_rdn_cert (1669218368037 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1669218368039 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (407000611959317751852448273208726232584503862532464956876194098314990435138963450080315510759799657985599771975536142077707033272530889604118949738736213621670734968517443159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 72121012069315157668853199352844846787659370684366403084915032968969168796295085594681791637460142802754325130752518147509824918551992656216404378058846736898041201645584383 rfl
  have hInt17 : (407000611959317751852448273208726232584503862532464956876194098314990435138963450080315510759799657985599771975536142077707033272530889604118949738736213621670734968517443159 : Int) * 1099511627776 ≤ (1669218368039 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 195969678717378861485227036817335523778883612886560603173766530078104189129247760450258028924031407667903294299294651668145068392556021034851202031511047663101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS003G020082F03AtanPositive.hi) = N3.frac (1669218368039) 1099511627776 := root129_rup_cert (1669218368039 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G020082F03AtanValue.lo = N3.frac (1669218368037) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G020082F03AtanValue.hi = N3.frac (1669218368039) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1669218368037 : Int) * 1099511627776 = (1669218368037 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G020082F03AtanPositive.lo) = q11EdgeS003G020082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1669218368039 : Int) * 1099511627776 = (1669218368039 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G020082F03AtanPositive.hi) = q11EdgeS003G020082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G020082F03 : EV := ⟨⟨((2735886069307 : Rat) / 549755813888), ((2735886069311 : Rat) / 549755813888)⟩, ⟨((972723102135 : Rat) / 549755813888), ((1945446204271 : Rat) / 1099511627776)⟩, ⟨((1669218368037 : Rat) / 1099511627776), ((1669218368039 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G020082F03AtU_exact : edge q11EdgeS003G020082F03U q11EdgeS003G020082Y = q11EdgeS003G020082F03 := by
  refine q11Edge082_exact q11EdgeS003G020082F03U q11EdgeS003G020082Y q11EdgeS003G020082F03LogArgument q11EdgeS003G020082F03AtanArgument q11EdgeS003G020082F03LogValue q11EdgeS003G020082F03AtanValue q11EdgeS003G020082F03
    q11EdgeS003G020082F03LogArgument_exact q11EdgeS003G020082F03AtanArgument_exact q11EdgeS003G020082F03LogValue_exact q11EdgeS003G020082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F03U = N3.frac (7462025790117644164269) (1273591196524462405000) := rfl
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
  have hInt18 : (0 : Int) * 1273591196524462405000 ≤ (7462025790117644164269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7462025790117644164269 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G020082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254718239304892481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254718239304892480 rfl
  have hInt22 : (0 : Int) * 254718239304892481 ≤ (78649409945000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78649409945000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G020082F03LogValue.lo = N3.frac (972723102135) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G020082F03LogValue.hi = N3.frac (1945446204271) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (972723102135 : Int) * (549755813888 : Int) = (972723102135 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F03LogValue.lo) = N3.frac (972723102135) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1945446204271 : Int) * (1099511627776 : Int) = (1945446204271 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F03LogValue.hi) = N3.frac (1945446204271) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G020082F03AtanValue.lo = N3.frac (1669218368037) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G020082F03AtanValue.hi = N3.frac (1669218368039) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((972723102135 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (422967288247 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F03LogValue.lo) - (1 : Rat)) = N3.frac (422967288247) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (700164164805897586362432880640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7462025790117644164269 : Int) * (422967288247 : Int) * (700164164805897586362432880640000 : Int) = (3156192813275237523268943541046443 : Int) * 1273591196524462405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F03LogValue.lo) - (1 : Rat))) = N3.frac (3156192813275237523268943541046443) (700164164805897586362432880640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (78649409945000000 : Int) * (1669218368037 : Int) * (4376026030036859914765205504 : Int) = (2051297495554154655124453125 : Int) * 254718239304892481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G020082Y * q11EdgeS003G020082F03AtanValue.lo) = N3.frac (2051297495554154655124453125) (4376026030036859914765205504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (700164164805897586362432880640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (700164164805897586362432880640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3156192813275237523268943541046443 : Int) * 4376026030036859914765205504 + (2051297495554154655124453125 : Int) * 700164164805897586362432880640000) * (700164164805897586362432880640000 : Int) = (3484400412563902268088856041046443 : Int) * 700164164805897586362432880640000 * 4376026030036859914765205504 := rfl
  have hBridge57 : ((q11EdgeS003G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F03AtanValue.lo)) = N3.frac (3484400412563902268088856041046443) (700164164805897586362432880640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1945446204271 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (845934576495 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F03LogValue.hi) - (1 : Rat)) = N3.frac (845934576495) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (280065665922359034544973152256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7462025790117644164269 : Int) * (845934576495 : Int) * (280065665922359034544973152256000 : Int) = (1262477125311587414465600945251431 : Int) * 1273591196524462405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F03LogValue.hi) - (1 : Rat))) = N3.frac (1262477125311587414465600945251431) (280065665922359034544973152256000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (78649409945000000 : Int) * (1669218368039 : Int) * (4376026030036859914765205504 : Int) = (2051297495556612449185234375 : Int) * 254718239304892481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G020082Y * q11EdgeS003G020082F03AtanValue.hi) = N3.frac (2051297495556612449185234375) (4376026030036859914765205504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (280065665922359034544973152256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (280065665922359034544973152256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1262477125311587414465600945251431 : Int) * 4376026030036859914765205504 + (2051297495556612449185234375 : Int) * 280065665922359034544973152256000) * (280065665922359034544973152256000 : Int) = (1393760165027210611213455945251431 : Int) * 280065665922359034544973152256000 * 4376026030036859914765205504 := rfl
  have hBridge77 : ((q11EdgeS003G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F03AtanValue.hi)) = N3.frac (1393760165027210611213455945251431) (280065665922359034544973152256000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (700164164805897586362432880640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5471772138614 : Int) * 700164164805897586362432880640000 ≤ (3484400412563902268088856041046443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 650756074726322089140216311840768 rfl
  have hInt80 : (3484400412563902268088856041046443 : Int) * 1099511627776 < ((5471772138614 : Int)+1) * 700164164805897586362432880640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49408090079575497222216568799231 rfl
  have hBridge81 : (rdn ((q11EdgeS003G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F03AtanValue.lo))) = N3.frac (5471772138614) 1099511627776 := root129_rdn_cert (5471772138614 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (280065665922359034544973152256000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5471772138622 : Int)-1) * 280065665922359034544973152256000 < (1393760165027210611213455945251431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113711474538262033024665524371455 rfl
  have hInt84 : (1393760165027210611213455945251431 : Int) * 1099511627776 ≤ (5471772138622 : Int) * 280065665922359034544973152256000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166354191384097001520307627884544 rfl
  have hBridge85 : (rup ((q11EdgeS003G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F03AtanValue.hi))) = N3.frac (5471772138622) 1099511627776 := root129_rup_cert (5471772138622 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G020082F03.g.lo = N3.frac (2735886069307) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5471772138614 : Int) * 549755813888 = (2735886069307 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F03AtanValue.lo))) = q11EdgeS003G020082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G020082F03.g.hi = N3.frac (2735886069311) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5471772138622 : Int) * 549755813888 = (2735886069311 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F03AtanValue.hi))) = q11EdgeS003G020082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G020082F03.l.lo = N3.frac (972723102135) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (972723102135 : Int) * 549755813888 = (972723102135 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F03LogValue.lo) = q11EdgeS003G020082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G020082F03.l.hi = N3.frac (1945446204271) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1945446204271 : Int) * 1099511627776 = (1945446204271 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F03LogValue.hi) = q11EdgeS003G020082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G020082F03.a.lo = N3.frac (1669218368037) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1669218368037 : Int) * 1099511627776 = (1669218368037 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G020082F03AtanValue.lo = q11EdgeS003G020082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G020082F03.a.hi = N3.frac (1669218368039) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1669218368039 : Int) * 1099511627776 = (1669218368039 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G020082F03AtanValue.hi = q11EdgeS003G020082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G020082F03_exact : edge (q11EdgeS003G020082X + frequencyEdge 3) q11EdgeS003G020082Y = q11EdgeS003G020082F03 := by
  rw [q11EdgeS003G020082F03U_exact]
  exact q11EdgeS003G020082F03AtU_exact

end Li2Lean.P0.Q11Data
end
