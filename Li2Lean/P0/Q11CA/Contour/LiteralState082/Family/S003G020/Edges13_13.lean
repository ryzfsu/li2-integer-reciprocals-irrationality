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
def q11EdgeS003G020082F04U : Rat := ((8735616986642106569269 : Rat) / 1273591196524462405000)
def q11EdgeS003G020082F04LogArgument : Rat := ((76465647379427534925644849852766405095194361 : Rat) / 1622034535864611819557033574258384025000000)
def q11EdgeS003G020082F04AtanArgument : Rat := ((8735616986642106569269 : Rat) / 393247049725000000000)
theorem q11EdgeS003G020082F04U_exact : q11EdgeS003G020082X + frequencyEdge 4 = q11EdgeS003G020082F04U := by
  have hBridge1 : q11EdgeS003G020082X = N3.frac (3004456602282025746769) (1273591196524462405000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004456602282025746769 : Int) * 2 + (9 : Int) * 1273591196524462405000) * (1273591196524462405000 : Int) = (8735616986642106569269 : Int) * 1273591196524462405000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G020082X + frequencyEdge 4) = N3.frac (8735616986642106569269) (1273591196524462405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G020082F04U = N3.frac (8735616986642106569269) (1273591196524462405000) := rfl
  have hInt9 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8735616986642106569269 : Int) * 1273591196524462405000 = (8735616986642106569269 : Int) * 1273591196524462405000 := rfl
  have hBridge12 : (q11EdgeS003G020082X + frequencyEdge 4) = q11EdgeS003G020082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G020082F04LogArgument_exact : q11EdgeS003G020082F04U ^ 2 + q11EdgeS003G020082Y ^ 2 = q11EdgeS003G020082F04LogArgument := by
  have hBridge1 : q11EdgeS003G020082F04U = N3.frac (8735616986642106569269) (1273591196524462405000) := rfl
  have hInt2 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8735616986642106569269 : Int) * (8735616986642106569269 : Int) * (1622034535864611819557033574258384025000000 : Int) = (76311004137310118303069224852766405095194361 : Int) * 1273591196524462405000 * 1273591196524462405000 := rfl
  have hBridge6 : (q11EdgeS003G020082F04U * q11EdgeS003G020082F04U) = N3.frac (76311004137310118303069224852766405095194361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F04U ^ 2) = (q11EdgeS003G020082F04U * q11EdgeS003G020082F04U) := pow_two q11EdgeS003G020082F04U
  have hBridge8 : (q11EdgeS003G020082F04U ^ 2) = N3.frac (76311004137310118303069224852766405095194361) (1622034535864611819557033574258384025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((76311004137310118303069224852766405095194361 : Int) * 64881381434584472782281342970335361 + (6185729684696664903025000000000000 : Int) * 1622034535864611819557033574258384025000000) * (1622034535864611819557033574258384025000000 : Int) = (76465647379427534925644849852766405095194361 : Int) * 1622034535864611819557033574258384025000000 * 64881381434584472782281342970335361 := rfl
  have hBridge21 : ((q11EdgeS003G020082F04U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = N3.frac (76465647379427534925644849852766405095194361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G020082F04LogArgument = N3.frac (76465647379427534925644849852766405095194361) (1622034535864611819557033574258384025000000) := rfl
  have hInt23 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76465647379427534925644849852766405095194361 : Int) * 1622034535864611819557033574258384025000000 = (76465647379427534925644849852766405095194361 : Int) * 1622034535864611819557033574258384025000000 := rfl
  have hBridge26 : ((q11EdgeS003G020082F04U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = q11EdgeS003G020082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G020082F04AtanArgument_exact : q11EdgeS003G020082F04U / q11EdgeS003G020082Y = q11EdgeS003G020082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G020082F04U = N3.frac (8735616986642106569269) (1273591196524462405000) := rfl
  have hBridge2 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78649409945000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8735616986642106569269 : Int) * 254718239304892481 * (393247049725000000000 : Int) = (8735616986642106569269 : Int) * 1273591196524462405000 * (78649409945000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G020082F04U / q11EdgeS003G020082Y) = N3.frac (8735616986642106569269) (393247049725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G020082F04AtanArgument = N3.frac (8735616986642106569269) (393247049725000000000) := rfl
  have hInt10 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8735616986642106569269 : Int) * 393247049725000000000 = (8735616986642106569269 : Int) * 393247049725000000000 := rfl
  have hBridge13 : (q11EdgeS003G020082F04U / q11EdgeS003G020082Y) = q11EdgeS003G020082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G020082F04LogK : Int := 6
def q11EdgeS003G020082F04LogDown : Rat := ((809890165715 : Rat) / 1099511627776)
def q11EdgeS003G020082F04LogUp : Rat := ((202472541429 : Rat) / 274877906944)
def q11EdgeS003G020082F04LogY : Rat := ((-289621462061 : Rat) / 1909401793491)
theorem q11EdgeS003G020082F04LogK_exact : logRed q11EdgeS003G020082F04LogArgument = q11EdgeS003G020082F04LogK := by
  have hBridge1 : q11EdgeS003G020082F04LogArgument = N3.frac (76465647379427534925644849852766405095194361) (1622034535864611819557033574258384025000000) := rfl
  have hInt2 : (1622034535864611819557033574258384025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-146784101281435277460091362657084037680759 : Int) * 76465647379427534925644849852766405095194361 + (6919668528210208605819979322081192967848431 : Int) * 1622034535864611819557033574258384025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G020082F04LogArgument.num = (76465647379427534925644849852766405095194361 : Int) ∧ q11EdgeS003G020082F04LogArgument.den = (1622034535864611819557033574258384025000000 : Nat) := N3.canonical hInt2 (-146784101281435277460091362657084037680759) (6919668528210208605819979322081192967848431) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 76465647379427534925644849852766405095194361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (76465647379427534925644849852766405095194361 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 76465647379427534925644849852766405095194361 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (76465647379427534925644849852766405095194361 : Int) * 1 * (51905105147667578225825074376268288800000000 : Int) = (76465647379427534925644849852766405095194361 : Int) * 1622034535864611819557033574258384025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G020082F04LogArgument / pow2z (5 : Int)) = N3.frac (76465647379427534925644849852766405095194361) (51905105147667578225825074376268288800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (51905105147667578225825074376268288800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51905105147667578225825074376268288799999999 rfl
  have hInt41 : (4 : Int) * 51905105147667578225825074376268288800000000 < (76465647379427534925644849852766405095194361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21776521547612291873634252053226060085583082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G020082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G020082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G020082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 76465647379427534925644849852766405095194361 : Int) - (Nat.log2 1622034535864611819557033574258384025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G020082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G020082F04LogDown_exact : rdn (q11EdgeS003G020082F04LogArgument / pow2z q11EdgeS003G020082F04LogK) = q11EdgeS003G020082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G020082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G020082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F04LogArgument = N3.frac (76465647379427534925644849852766405095194361) (1622034535864611819557033574258384025000000) := rfl
  have hInt10 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (103810210295335156451650148752536577600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76465647379427534925644849852766405095194361 : Int) * 1 * (103810210295335156451650148752536577600000000 : Int) = (76465647379427534925644849852766405095194361 : Int) * 1622034535864611819557033574258384025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F04LogArgument / pow2z q11EdgeS003G020082F04LogK) = N3.frac (76465647379427534925644849852766405095194361) (103810210295335156451650148752536577600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103810210295335156451650148752536577600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (809890165715 : Int) * 103810210295335156451650148752536577600000000 ≤ (76465647379427534925644849852766405095194361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102008671038469629690054643842015114206171136 rfl
  have hInt18 : (76465647379427534925644849852766405095194361 : Int) * 1099511627776 < ((809890165715 : Int)+1) * 103810210295335156451650148752536577600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1801539256865526761595504910521463393828863 rfl
  have hBridge19 : (rdn (q11EdgeS003G020082F04LogArgument / pow2z q11EdgeS003G020082F04LogK)) = N3.frac (809890165715) 1099511627776 := root129_rdn_cert (809890165715 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082F04LogDown = N3.frac (809890165715) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (809890165715 : Int) * 1099511627776 = (809890165715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G020082F04LogArgument / pow2z q11EdgeS003G020082F04LogK)) = q11EdgeS003G020082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082F04LogUp_exact : rup (q11EdgeS003G020082F04LogArgument / pow2z q11EdgeS003G020082F04LogK) = q11EdgeS003G020082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G020082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G020082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F04LogArgument = N3.frac (76465647379427534925644849852766405095194361) (1622034535864611819557033574258384025000000) := rfl
  have hInt10 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (103810210295335156451650148752536577600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76465647379427534925644849852766405095194361 : Int) * 1 * (103810210295335156451650148752536577600000000 : Int) = (76465647379427534925644849852766405095194361 : Int) * 1622034535864611819557033574258384025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F04LogArgument / pow2z q11EdgeS003G020082F04LogK) = N3.frac (76465647379427534925644849852766405095194361) (103810210295335156451650148752536577600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103810210295335156451650148752536577600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((809890165716 : Int)-1) * 103810210295335156451650148752536577600000000 < (76465647379427534925644849852766405095194361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102008671038469629690054643842015114206171135 rfl
  have hInt18 : (76465647379427534925644849852766405095194361 : Int) * 1099511627776 ≤ (809890165716 : Int) * 103810210295335156451650148752536577600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1801539256865526761595504910521463393828864 rfl
  have hBridge19 : (rup (q11EdgeS003G020082F04LogArgument / pow2z q11EdgeS003G020082F04LogK)) = N3.frac (809890165716) 1099511627776 := root129_rup_cert (809890165716 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082F04LogUp = N3.frac (202472541429) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (809890165716 : Int) * 274877906944 = (202472541429 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G020082F04LogArgument / pow2z q11EdgeS003G020082F04LogK)) = q11EdgeS003G020082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082F04LogY_exact : logCoordinate q11EdgeS003G020082F04LogDown = q11EdgeS003G020082F04LogY := by
  have hBridge1 : q11EdgeS003G020082F04LogDown = N3.frac (809890165715) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((809890165715 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-289621462061 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G020082F04LogDown - (1 : Rat)) = N3.frac (-289621462061) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((809890165715 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1909401793491 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G020082F04LogDown + (1 : Rat)) = N3.frac (1909401793491) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-289621462061 : Int) * 1099511627776 * (1909401793491 : Int) = (-289621462061 : Int) * 1099511627776 * (1909401793491 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G020082F04LogDown - (1 : Rat)) / (q11EdgeS003G020082F04LogDown + (1 : Rat))) = N3.frac (-289621462061) (1909401793491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G020082F04LogDown = ((q11EdgeS003G020082F04LogDown - (1 : Rat)) / (q11EdgeS003G020082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G020082F04LogDown = N3.frac (-289621462061) (1909401793491) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G020082F04LogY = N3.frac (-289621462061) (1909401793491) := rfl
  have hInt23 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-289621462061 : Int) * 1909401793491 = (-289621462061 : Int) * 1909401793491 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G020082F04LogDown = q11EdgeS003G020082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G020082F04LogH0 : Rat := ((83306152193241258131965563545850124931068727691824266101330279304520163930109280073693717069823373840717777980911143055186724 : Rat) / 82663299549144720438893483792856187475684102324687878694662885509718352363369145402369232498273391323902720747199827453489795)
def q11EdgeS003G020082F04LogH1 : Rat := ((7663902152310415136384749597156797885678323058994338718490262167206297253530304096709108855088326649 : Rat) / 22673474877548976194847807382768473471312291567959593715143897856093700740264882021743037414043789195)
def q11EdgeS003G020082F04LogH2 : Rat := ((1264621427921235427787636977004399020861137872506029170412670475058124028704 : Rat) / 6219041168532251987204067879447262418616316381761330840577518393811025696595)
def q11EdgeS003G020082F04LogH3 : Rat := ((49625768954663236495651351355850192655466565668237 : Rat) / 341160525810677689253497937241548093667418593954399)
def q11EdgeS003G020082F04LogH4 : Rat := ((1513292319275195661886940 : Rat) / 13367989099617707169879297)
def q11EdgeS003G020082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082F04LogP1 : Rat := ((83880591286351262367721 : Rat) / 3645815208986647409967081)
def q11EdgeS003G020082F04LogP2 : Rat := ((7035953594547907323998039065809388963022733841 : Rat) / 13291968538078351529357062489930445207821503660561)
def q11EdgeS003G020082F04LogP3 : Rat := ((590179947774007037909681473107811840674926565347705519932140052746361 : Rat) / 48460061053498067432758970489199447417789478299438941614889753718007992441)
def q11EdgeS003G020082F04LogP4 : Rat := ((49504642984631617847226053263758637742237642791451491115335803492294013738984510593526613281 : Rat) / 176676427617264749570242654930663429646589284945139691286835567709821044729336743026569122706834721)
def q11EdgeS003G020082F04LogP5 : Rat := ((4152478724970621034024076256968180112930115452887010569036321897967014466412935593624173329260567034562510384302601 : Rat) / 644129606876452367056312860723554707602733264867697756062308198777026122311967366771708305181351101225216005822336317819401)
def q11EdgeS003G020082F04LogP6 : Rat := ((348312370754529674821412499905019727886466840355832339800684985569668184725961839110060737707646231817800335470536731666706667258598742321 : Rat) / 2348377517308760225209269435447636109509497374609529974282421034019877278251541613661912894679513449670351725738332595530613725680191355155113138481)
theorem q11EdgeS003G020082F04LogH6_exact : hsum (q11EdgeS003G020082F04LogY ^ 2) 6 0 = q11EdgeS003G020082F04LogH6 := by
  have hBridge1 : q11EdgeS003G020082F04LogY = N3.frac (-289621462061) (1909401793491) := rfl
  have hInt2 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-289621462061 : Int) * (-289621462061 : Int) * (3645815208986647409967081 : Int) = (83880591286351262367721 : Int) * 1909401793491 * 1909401793491 := rfl
  have hBridge6 : (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) = N3.frac (83880591286351262367721) (3645815208986647409967081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F04LogY ^ 2) = (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) := pow_two q11EdgeS003G020082F04LogY
  have hBridge8 : (q11EdgeS003G020082F04LogY ^ 2) = N3.frac (83880591286351262367721) (3645815208986647409967081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G020082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G020082F04LogH5_exact : hsum (q11EdgeS003G020082F04LogY ^ 2) 5 1 = q11EdgeS003G020082F04LogH5 := by
  have hBridge1 : q11EdgeS003G020082F04LogY = N3.frac (-289621462061) (1909401793491) := rfl
  have hInt2 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-289621462061 : Int) * (-289621462061 : Int) * (3645815208986647409967081 : Int) = (83880591286351262367721 : Int) * 1909401793491 * 1909401793491 := rfl
  have hBridge6 : (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) = N3.frac (83880591286351262367721) (3645815208986647409967081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F04LogY ^ 2) = (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) := pow_two q11EdgeS003G020082F04LogY
  have hBridge8 : (q11EdgeS003G020082F04LogY ^ 2) = N3.frac (83880591286351262367721) (3645815208986647409967081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83880591286351262367721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3645815208986647409967081 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G020082F04LogY ^ 2) * q11EdgeS003G020082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082F04LogY ^ 2) * q11EdgeS003G020082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082F04LogY ^ 2) * q11EdgeS003G020082F04LogH6)) = q11EdgeS003G020082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F04LogY ^ 2) 5 0 q11EdgeS003G020082F04LogH6 q11EdgeS003G020082F04LogH5 q11EdgeS003G020082F04LogH6_exact hBridge32
theorem q11EdgeS003G020082F04LogH4_exact : hsum (q11EdgeS003G020082F04LogY ^ 2) 4 2 = q11EdgeS003G020082F04LogH4 := by
  have hBridge1 : q11EdgeS003G020082F04LogY = N3.frac (-289621462061) (1909401793491) := rfl
  have hInt2 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-289621462061 : Int) * (-289621462061 : Int) * (3645815208986647409967081 : Int) = (83880591286351262367721 : Int) * 1909401793491 * 1909401793491 := rfl
  have hBridge6 : (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) = N3.frac (83880591286351262367721) (3645815208986647409967081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F04LogY ^ 2) = (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) := pow_two q11EdgeS003G020082F04LogY
  have hBridge8 : (q11EdgeS003G020082F04LogY ^ 2) = N3.frac (83880591286351262367721) (3645815208986647409967081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F04LogH4 = N3.frac (1513292319275195661886940) (13367989099617707169879297) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40103967298853121509637891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83880591286351262367721 : Int) * (1 : Int) * (40103967298853121509637891 : Int) = (83880591286351262367721 : Int) * 3645815208986647409967081 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G020082F04LogY ^ 2) * q11EdgeS003G020082F04LogH5) = N3.frac (83880591286351262367721) (40103967298853121509637891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40103967298853121509637891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13367989099617707169879297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40103967298853121509637891 + (83880591286351262367721 : Int) * 9) * (13367989099617707169879297 : Int) = (1513292319275195661886940 : Int) * 9 * 40103967298853121509637891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082F04LogY ^ 2) * q11EdgeS003G020082F04LogH5)) = N3.frac (1513292319275195661886940) (13367989099617707169879297) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13367989099617707169879297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13367989099617707169879297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1513292319275195661886940 : Int) * 13367989099617707169879297 = (1513292319275195661886940 : Int) * 13367989099617707169879297 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082F04LogY ^ 2) * q11EdgeS003G020082F04LogH5)) = q11EdgeS003G020082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F04LogY ^ 2) 4 1 q11EdgeS003G020082F04LogH5 q11EdgeS003G020082F04LogH4 q11EdgeS003G020082F04LogH5_exact hBridge32
theorem q11EdgeS003G020082F04LogH3_exact : hsum (q11EdgeS003G020082F04LogY ^ 2) 3 3 = q11EdgeS003G020082F04LogH3 := by
  have hBridge1 : q11EdgeS003G020082F04LogY = N3.frac (-289621462061) (1909401793491) := rfl
  have hInt2 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-289621462061 : Int) * (-289621462061 : Int) * (3645815208986647409967081 : Int) = (83880591286351262367721 : Int) * 1909401793491 * 1909401793491 := rfl
  have hBridge6 : (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) = N3.frac (83880591286351262367721) (3645815208986647409967081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F04LogY ^ 2) = (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) := pow_two q11EdgeS003G020082F04LogY
  have hBridge8 : (q11EdgeS003G020082F04LogY ^ 2) = N3.frac (83880591286351262367721) (3645815208986647409967081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F04LogH3 = N3.frac (49625768954663236495651351355850192655466565668237) (341160525810677689253497937241548093667418593954399) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F04LogH4 = N3.frac (1513292319275195661886940) (13367989099617707169879297) := rfl
  have hInt19 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13367989099617707169879297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48737217972953955607642562463078299095345513422057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83880591286351262367721 : Int) * (1513292319275195661886940 : Int) * (48737217972953955607642562463078299095345513422057 : Int) = (126935854529897269715541270395984794303007463740 : Int) * 3645815208986647409967081 * 13367989099617707169879297 := rfl
  have hBridge23 : ((q11EdgeS003G020082F04LogY ^ 2) * q11EdgeS003G020082F04LogH4) = N3.frac (126935854529897269715541270395984794303007463740) (48737217972953955607642562463078299095345513422057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48737217972953955607642562463078299095345513422057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (341160525810677689253497937241548093667418593954399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48737217972953955607642562463078299095345513422057 + (126935854529897269715541270395984794303007463740 : Int) * 7) * (341160525810677689253497937241548093667418593954399 : Int) = (49625768954663236495651351355850192655466565668237 : Int) * 7 * 48737217972953955607642562463078299095345513422057 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082F04LogY ^ 2) * q11EdgeS003G020082F04LogH4)) = N3.frac (49625768954663236495651351355850192655466565668237) (341160525810677689253497937241548093667418593954399) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (341160525810677689253497937241548093667418593954399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (341160525810677689253497937241548093667418593954399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49625768954663236495651351355850192655466565668237 : Int) * 341160525810677689253497937241548093667418593954399 = (49625768954663236495651351355850192655466565668237 : Int) * 341160525810677689253497937241548093667418593954399 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082F04LogY ^ 2) * q11EdgeS003G020082F04LogH4)) = q11EdgeS003G020082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F04LogY ^ 2) 3 2 q11EdgeS003G020082F04LogH4 q11EdgeS003G020082F04LogH3 q11EdgeS003G020082F04LogH4_exact hBridge32
theorem q11EdgeS003G020082F04LogH2_exact : hsum (q11EdgeS003G020082F04LogY ^ 2) 2 4 = q11EdgeS003G020082F04LogH2 := by
  have hBridge1 : q11EdgeS003G020082F04LogY = N3.frac (-289621462061) (1909401793491) := rfl
  have hInt2 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-289621462061 : Int) * (-289621462061 : Int) * (3645815208986647409967081 : Int) = (83880591286351262367721 : Int) * 1909401793491 * 1909401793491 := rfl
  have hBridge6 : (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) = N3.frac (83880591286351262367721) (3645815208986647409967081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F04LogY ^ 2) = (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) := pow_two q11EdgeS003G020082F04LogY
  have hBridge8 : (q11EdgeS003G020082F04LogY ^ 2) = N3.frac (83880591286351262367721) (3645815208986647409967081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F04LogH2 = N3.frac (1264621427921235427787636977004399020861137872506029170412670475058124028704) (6219041168532251987204067879447262418616316381761330840577518393811025696595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F04LogH3 = N3.frac (49625768954663236495651351355850192655466565668237) (341160525810677689253497937241548093667418593954399) := rfl
  have hInt19 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (341160525810677689253497937241548093667418593954399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1243808233706450397440813575889452483723263276352266168115503678762205139319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83880591286351262367721 : Int) * (49625768954663236495651351355850192655466565668237 : Int) * (1243808233706450397440813575889452483723263276352266168115503678762205139319 : Int) = (4162638842957006069364680222989307427574919230752600459433359259183777877 : Int) * 3645815208986647409967081 * 341160525810677689253497937241548093667418593954399 := rfl
  have hBridge23 : ((q11EdgeS003G020082F04LogY ^ 2) * q11EdgeS003G020082F04LogH3) = N3.frac (4162638842957006069364680222989307427574919230752600459433359259183777877) (1243808233706450397440813575889452483723263276352266168115503678762205139319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1243808233706450397440813575889452483723263276352266168115503678762205139319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6219041168532251987204067879447262418616316381761330840577518393811025696595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1243808233706450397440813575889452483723263276352266168115503678762205139319 + (4162638842957006069364680222989307427574919230752600459433359259183777877 : Int) * 5) * (6219041168532251987204067879447262418616316381761330840577518393811025696595 : Int) = (1264621427921235427787636977004399020861137872506029170412670475058124028704 : Int) * 5 * 1243808233706450397440813575889452483723263276352266168115503678762205139319 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082F04LogY ^ 2) * q11EdgeS003G020082F04LogH3)) = N3.frac (1264621427921235427787636977004399020861137872506029170412670475058124028704) (6219041168532251987204067879447262418616316381761330840577518393811025696595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6219041168532251987204067879447262418616316381761330840577518393811025696595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6219041168532251987204067879447262418616316381761330840577518393811025696595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1264621427921235427787636977004399020861137872506029170412670475058124028704 : Int) * 6219041168532251987204067879447262418616316381761330840577518393811025696595 = (1264621427921235427787636977004399020861137872506029170412670475058124028704 : Int) * 6219041168532251987204067879447262418616316381761330840577518393811025696595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082F04LogY ^ 2) * q11EdgeS003G020082F04LogH3)) = q11EdgeS003G020082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F04LogY ^ 2) 2 3 q11EdgeS003G020082F04LogH3 q11EdgeS003G020082F04LogH2 q11EdgeS003G020082F04LogH3_exact hBridge32
theorem q11EdgeS003G020082F04LogH1_exact : hsum (q11EdgeS003G020082F04LogY ^ 2) 1 5 = q11EdgeS003G020082F04LogH1 := by
  have hBridge1 : q11EdgeS003G020082F04LogY = N3.frac (-289621462061) (1909401793491) := rfl
  have hInt2 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-289621462061 : Int) * (-289621462061 : Int) * (3645815208986647409967081 : Int) = (83880591286351262367721 : Int) * 1909401793491 * 1909401793491 := rfl
  have hBridge6 : (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) = N3.frac (83880591286351262367721) (3645815208986647409967081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F04LogY ^ 2) = (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) := pow_two q11EdgeS003G020082F04LogY
  have hBridge8 : (q11EdgeS003G020082F04LogY ^ 2) = N3.frac (83880591286351262367721) (3645815208986647409967081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F04LogH1 = N3.frac (7663902152310415136384749597156797885678323058994338718490262167206297253530304096709108855088326649) (22673474877548976194847807382768473471312291567959593715143897856093700740264882021743037414043789195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F04LogH2 = N3.frac (1264621427921235427787636977004399020861137872506029170412670475058124028704) (6219041168532251987204067879447262418616316381761330840577518393811025696595) := rfl
  have hInt19 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6219041168532251987204067879447262418616316381761330840577518393811025696595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22673474877548976194847807382768473471312291567959593715143897856093700740264882021743037414043789195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83880591286351262367721 : Int) * (1264621427921235427787636977004399020861137872506029170412670475058124028704 : Int) * (22673474877548976194847807382768473471312291567959593715143897856093700740264882021743037414043789195 : Int) = (106077193127423071435480469567306728574225869674474146775629548508397006775343422794763050407063584 : Int) * 3645815208986647409967081 * 6219041168532251987204067879447262418616316381761330840577518393811025696595 := rfl
  have hBridge23 : ((q11EdgeS003G020082F04LogY ^ 2) * q11EdgeS003G020082F04LogH2) = N3.frac (106077193127423071435480469567306728574225869674474146775629548508397006775343422794763050407063584) (22673474877548976194847807382768473471312291567959593715143897856093700740264882021743037414043789195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22673474877548976194847807382768473471312291567959593715143897856093700740264882021743037414043789195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22673474877548976194847807382768473471312291567959593715143897856093700740264882021743037414043789195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22673474877548976194847807382768473471312291567959593715143897856093700740264882021743037414043789195 + (106077193127423071435480469567306728574225869674474146775629548508397006775343422794763050407063584 : Int) * 3) * (22673474877548976194847807382768473471312291567959593715143897856093700740264882021743037414043789195 : Int) = (7663902152310415136384749597156797885678323058994338718490262167206297253530304096709108855088326649 : Int) * 3 * 22673474877548976194847807382768473471312291567959593715143897856093700740264882021743037414043789195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082F04LogY ^ 2) * q11EdgeS003G020082F04LogH2)) = N3.frac (7663902152310415136384749597156797885678323058994338718490262167206297253530304096709108855088326649) (22673474877548976194847807382768473471312291567959593715143897856093700740264882021743037414043789195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22673474877548976194847807382768473471312291567959593715143897856093700740264882021743037414043789195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22673474877548976194847807382768473471312291567959593715143897856093700740264882021743037414043789195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7663902152310415136384749597156797885678323058994338718490262167206297253530304096709108855088326649 : Int) * 22673474877548976194847807382768473471312291567959593715143897856093700740264882021743037414043789195 = (7663902152310415136384749597156797885678323058994338718490262167206297253530304096709108855088326649 : Int) * 22673474877548976194847807382768473471312291567959593715143897856093700740264882021743037414043789195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082F04LogY ^ 2) * q11EdgeS003G020082F04LogH2)) = q11EdgeS003G020082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F04LogY ^ 2) 1 4 q11EdgeS003G020082F04LogH2 q11EdgeS003G020082F04LogH1 q11EdgeS003G020082F04LogH2_exact hBridge32
theorem q11EdgeS003G020082F04LogH0_exact : hsum (q11EdgeS003G020082F04LogY ^ 2) 0 6 = q11EdgeS003G020082F04LogH0 := by
  have hBridge1 : q11EdgeS003G020082F04LogY = N3.frac (-289621462061) (1909401793491) := rfl
  have hInt2 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-289621462061 : Int) * (-289621462061 : Int) * (3645815208986647409967081 : Int) = (83880591286351262367721 : Int) * 1909401793491 * 1909401793491 := rfl
  have hBridge6 : (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) = N3.frac (83880591286351262367721) (3645815208986647409967081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F04LogY ^ 2) = (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) := pow_two q11EdgeS003G020082F04LogY
  have hBridge8 : (q11EdgeS003G020082F04LogY ^ 2) = N3.frac (83880591286351262367721) (3645815208986647409967081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F04LogH0 = N3.frac (83306152193241258131965563545850124931068727691824266101330279304520163930109280073693717069823373840717777980911143055186724) (82663299549144720438893483792856187475684102324687878694662885509718352363369145402369232498273391323902720747199827453489795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F04LogH1 = N3.frac (7663902152310415136384749597156797885678323058994338718490262167206297253530304096709108855088326649) (22673474877548976194847807382768473471312291567959593715143897856093700740264882021743037414043789195) := rfl
  have hInt19 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22673474877548976194847807382768473471312291567959593715143897856093700740264882021743037414043789195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82663299549144720438893483792856187475684102324687878694662885509718352363369145402369232498273391323902720747199827453489795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83880591286351262367721 : Int) * (7663902152310415136384749597156797885678323058994338718490262167206297253530304096709108855088326649 : Int) * (82663299549144720438893483792856187475684102324687878694662885509718352363369145402369232498273391323902720747199827453489795 : Int) = (642852644096537693072079752993937455384625367136387406667393794801811566740134671324484571549982516815057233711315601696929 : Int) * 3645815208986647409967081 * 22673474877548976194847807382768473471312291567959593715143897856093700740264882021743037414043789195 := rfl
  have hBridge23 : ((q11EdgeS003G020082F04LogY ^ 2) * q11EdgeS003G020082F04LogH1) = N3.frac (642852644096537693072079752993937455384625367136387406667393794801811566740134671324484571549982516815057233711315601696929) (82663299549144720438893483792856187475684102324687878694662885509718352363369145402369232498273391323902720747199827453489795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82663299549144720438893483792856187475684102324687878694662885509718352363369145402369232498273391323902720747199827453489795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82663299549144720438893483792856187475684102324687878694662885509718352363369145402369232498273391323902720747199827453489795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82663299549144720438893483792856187475684102324687878694662885509718352363369145402369232498273391323902720747199827453489795 + (642852644096537693072079752993937455384625367136387406667393794801811566740134671324484571549982516815057233711315601696929 : Int) * 1) * (82663299549144720438893483792856187475684102324687878694662885509718352363369145402369232498273391323902720747199827453489795 : Int) = (83306152193241258131965563545850124931068727691824266101330279304520163930109280073693717069823373840717777980911143055186724 : Int) * 1 * 82663299549144720438893483792856187475684102324687878694662885509718352363369145402369232498273391323902720747199827453489795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082F04LogY ^ 2) * q11EdgeS003G020082F04LogH1)) = N3.frac (83306152193241258131965563545850124931068727691824266101330279304520163930109280073693717069823373840717777980911143055186724) (82663299549144720438893483792856187475684102324687878694662885509718352363369145402369232498273391323902720747199827453489795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82663299549144720438893483792856187475684102324687878694662885509718352363369145402369232498273391323902720747199827453489795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82663299549144720438893483792856187475684102324687878694662885509718352363369145402369232498273391323902720747199827453489795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83306152193241258131965563545850124931068727691824266101330279304520163930109280073693717069823373840717777980911143055186724 : Int) * 82663299549144720438893483792856187475684102324687878694662885509718352363369145402369232498273391323902720747199827453489795 = (83306152193241258131965563545850124931068727691824266101330279304520163930109280073693717069823373840717777980911143055186724 : Int) * 82663299549144720438893483792856187475684102324687878694662885509718352363369145402369232498273391323902720747199827453489795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082F04LogY ^ 2) * q11EdgeS003G020082F04LogH1)) = q11EdgeS003G020082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F04LogY ^ 2) 0 5 q11EdgeS003G020082F04LogH1 q11EdgeS003G020082F04LogH0 q11EdgeS003G020082F04LogH1_exact hBridge32
theorem q11EdgeS003G020082F04LogP0_exact : (q11EdgeS003G020082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G020082F04LogP0 := by
  have hBridge1 : q11EdgeS003G020082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G020082F04LogP1_exact : (q11EdgeS003G020082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G020082F04LogP1 := by
  have hBridge1 : q11EdgeS003G020082F04LogP1 = N3.frac (83880591286351262367721) (3645815208986647409967081) := rfl
  have hBridge2 : q11EdgeS003G020082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082F04LogY = N3.frac (-289621462061) (1909401793491) := rfl
  have hInt4 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-289621462061 : Int) * (-289621462061 : Int) * (3645815208986647409967081 : Int) = (83880591286351262367721 : Int) * 1909401793491 * 1909401793491 := rfl
  have hBridge8 : (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) = N3.frac (83880591286351262367721) (3645815208986647409967081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F04LogY ^ 2) = (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) := pow_two q11EdgeS003G020082F04LogY
  have hBridge10 : (q11EdgeS003G020082F04LogY ^ 2) = N3.frac (83880591286351262367721) (3645815208986647409967081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (83880591286351262367721 : Int) * (3645815208986647409967081 : Int) = (83880591286351262367721 : Int) * 1 * 3645815208986647409967081 := rfl
  have hBridge15 : (q11EdgeS003G020082F04LogP0 * (q11EdgeS003G020082F04LogY ^ 2)) = N3.frac (83880591286351262367721) (3645815208986647409967081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83880591286351262367721 : Int) * 3645815208986647409967081 = (83880591286351262367721 : Int) * 3645815208986647409967081 := rfl
  have hBridge19 : (q11EdgeS003G020082F04LogP0 * (q11EdgeS003G020082F04LogY ^ 2)) = q11EdgeS003G020082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F04LogY ^ 2) 0 q11EdgeS003G020082F04LogP0 q11EdgeS003G020082F04LogP1 q11EdgeS003G020082F04LogP0_exact hBridge19
theorem q11EdgeS003G020082F04LogP2_exact : (q11EdgeS003G020082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G020082F04LogP2 := by
  have hBridge1 : q11EdgeS003G020082F04LogP2 = N3.frac (7035953594547907323998039065809388963022733841) (13291968538078351529357062489930445207821503660561) := rfl
  have hBridge2 : q11EdgeS003G020082F04LogP1 = N3.frac (83880591286351262367721) (3645815208986647409967081) := rfl
  have hBridge3 : q11EdgeS003G020082F04LogY = N3.frac (-289621462061) (1909401793491) := rfl
  have hInt4 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-289621462061 : Int) * (-289621462061 : Int) * (3645815208986647409967081 : Int) = (83880591286351262367721 : Int) * 1909401793491 * 1909401793491 := rfl
  have hBridge8 : (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) = N3.frac (83880591286351262367721) (3645815208986647409967081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F04LogY ^ 2) = (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) := pow_two q11EdgeS003G020082F04LogY
  have hBridge10 : (q11EdgeS003G020082F04LogY ^ 2) = N3.frac (83880591286351262367721) (3645815208986647409967081) := hBridge9.trans hBridge8
  have hInt11 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13291968538078351529357062489930445207821503660561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83880591286351262367721 : Int) * (83880591286351262367721 : Int) * (13291968538078351529357062489930445207821503660561 : Int) = (7035953594547907323998039065809388963022733841 : Int) * 3645815208986647409967081 * 3645815208986647409967081 := rfl
  have hBridge15 : (q11EdgeS003G020082F04LogP1 * (q11EdgeS003G020082F04LogY ^ 2)) = N3.frac (7035953594547907323998039065809388963022733841) (13291968538078351529357062489930445207821503660561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13291968538078351529357062489930445207821503660561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13291968538078351529357062489930445207821503660561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7035953594547907323998039065809388963022733841 : Int) * 13291968538078351529357062489930445207821503660561 = (7035953594547907323998039065809388963022733841 : Int) * 13291968538078351529357062489930445207821503660561 := rfl
  have hBridge19 : (q11EdgeS003G020082F04LogP1 * (q11EdgeS003G020082F04LogY ^ 2)) = q11EdgeS003G020082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F04LogY ^ 2) 1 q11EdgeS003G020082F04LogP1 q11EdgeS003G020082F04LogP2 q11EdgeS003G020082F04LogP1_exact hBridge19
theorem q11EdgeS003G020082F04LogP3_exact : (q11EdgeS003G020082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G020082F04LogP3 := by
  have hBridge1 : q11EdgeS003G020082F04LogP3 = N3.frac (590179947774007037909681473107811840674926565347705519932140052746361) (48460061053498067432758970489199447417789478299438941614889753718007992441) := rfl
  have hBridge2 : q11EdgeS003G020082F04LogP2 = N3.frac (7035953594547907323998039065809388963022733841) (13291968538078351529357062489930445207821503660561) := rfl
  have hBridge3 : q11EdgeS003G020082F04LogY = N3.frac (-289621462061) (1909401793491) := rfl
  have hInt4 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-289621462061 : Int) * (-289621462061 : Int) * (3645815208986647409967081 : Int) = (83880591286351262367721 : Int) * 1909401793491 * 1909401793491 := rfl
  have hBridge8 : (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) = N3.frac (83880591286351262367721) (3645815208986647409967081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F04LogY ^ 2) = (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) := pow_two q11EdgeS003G020082F04LogY
  have hBridge10 : (q11EdgeS003G020082F04LogY ^ 2) = N3.frac (83880591286351262367721) (3645815208986647409967081) := hBridge9.trans hBridge8
  have hInt11 : (13291968538078351529357062489930445207821503660561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48460061053498067432758970489199447417789478299438941614889753718007992441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7035953594547907323998039065809388963022733841 : Int) * (83880591286351262367721 : Int) * (48460061053498067432758970489199447417789478299438941614889753718007992441 : Int) = (590179947774007037909681473107811840674926565347705519932140052746361 : Int) * 13291968538078351529357062489930445207821503660561 * 3645815208986647409967081 := rfl
  have hBridge15 : (q11EdgeS003G020082F04LogP2 * (q11EdgeS003G020082F04LogY ^ 2)) = N3.frac (590179947774007037909681473107811840674926565347705519932140052746361) (48460061053498067432758970489199447417789478299438941614889753718007992441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48460061053498067432758970489199447417789478299438941614889753718007992441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48460061053498067432758970489199447417789478299438941614889753718007992441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (590179947774007037909681473107811840674926565347705519932140052746361 : Int) * 48460061053498067432758970489199447417789478299438941614889753718007992441 = (590179947774007037909681473107811840674926565347705519932140052746361 : Int) * 48460061053498067432758970489199447417789478299438941614889753718007992441 := rfl
  have hBridge19 : (q11EdgeS003G020082F04LogP2 * (q11EdgeS003G020082F04LogY ^ 2)) = q11EdgeS003G020082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F04LogY ^ 2) 2 q11EdgeS003G020082F04LogP2 q11EdgeS003G020082F04LogP3 q11EdgeS003G020082F04LogP2_exact hBridge19
theorem q11EdgeS003G020082F04LogP4_exact : (q11EdgeS003G020082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G020082F04LogP4 := by
  have hBridge1 : q11EdgeS003G020082F04LogP4 = N3.frac (49504642984631617847226053263758637742237642791451491115335803492294013738984510593526613281) (176676427617264749570242654930663429646589284945139691286835567709821044729336743026569122706834721) := rfl
  have hBridge2 : q11EdgeS003G020082F04LogP3 = N3.frac (590179947774007037909681473107811840674926565347705519932140052746361) (48460061053498067432758970489199447417789478299438941614889753718007992441) := rfl
  have hBridge3 : q11EdgeS003G020082F04LogY = N3.frac (-289621462061) (1909401793491) := rfl
  have hInt4 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-289621462061 : Int) * (-289621462061 : Int) * (3645815208986647409967081 : Int) = (83880591286351262367721 : Int) * 1909401793491 * 1909401793491 := rfl
  have hBridge8 : (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) = N3.frac (83880591286351262367721) (3645815208986647409967081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F04LogY ^ 2) = (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) := pow_two q11EdgeS003G020082F04LogY
  have hBridge10 : (q11EdgeS003G020082F04LogY ^ 2) = N3.frac (83880591286351262367721) (3645815208986647409967081) := hBridge9.trans hBridge8
  have hInt11 : (48460061053498067432758970489199447417789478299438941614889753718007992441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (176676427617264749570242654930663429646589284945139691286835567709821044729336743026569122706834721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (590179947774007037909681473107811840674926565347705519932140052746361 : Int) * (83880591286351262367721 : Int) * (176676427617264749570242654930663429646589284945139691286835567709821044729336743026569122706834721 : Int) = (49504642984631617847226053263758637742237642791451491115335803492294013738984510593526613281 : Int) * 48460061053498067432758970489199447417789478299438941614889753718007992441 * 3645815208986647409967081 := rfl
  have hBridge15 : (q11EdgeS003G020082F04LogP3 * (q11EdgeS003G020082F04LogY ^ 2)) = N3.frac (49504642984631617847226053263758637742237642791451491115335803492294013738984510593526613281) (176676427617264749570242654930663429646589284945139691286835567709821044729336743026569122706834721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (176676427617264749570242654930663429646589284945139691286835567709821044729336743026569122706834721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (176676427617264749570242654930663429646589284945139691286835567709821044729336743026569122706834721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49504642984631617847226053263758637742237642791451491115335803492294013738984510593526613281 : Int) * 176676427617264749570242654930663429646589284945139691286835567709821044729336743026569122706834721 = (49504642984631617847226053263758637742237642791451491115335803492294013738984510593526613281 : Int) * 176676427617264749570242654930663429646589284945139691286835567709821044729336743026569122706834721 := rfl
  have hBridge19 : (q11EdgeS003G020082F04LogP3 * (q11EdgeS003G020082F04LogY ^ 2)) = q11EdgeS003G020082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F04LogY ^ 2) 3 q11EdgeS003G020082F04LogP3 q11EdgeS003G020082F04LogP4 q11EdgeS003G020082F04LogP3_exact hBridge19
theorem q11EdgeS003G020082F04LogP5_exact : (q11EdgeS003G020082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G020082F04LogP5 := by
  have hBridge1 : q11EdgeS003G020082F04LogP5 = N3.frac (4152478724970621034024076256968180112930115452887010569036321897967014466412935593624173329260567034562510384302601) (644129606876452367056312860723554707602733264867697756062308198777026122311967366771708305181351101225216005822336317819401) := rfl
  have hBridge2 : q11EdgeS003G020082F04LogP4 = N3.frac (49504642984631617847226053263758637742237642791451491115335803492294013738984510593526613281) (176676427617264749570242654930663429646589284945139691286835567709821044729336743026569122706834721) := rfl
  have hBridge3 : q11EdgeS003G020082F04LogY = N3.frac (-289621462061) (1909401793491) := rfl
  have hInt4 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-289621462061 : Int) * (-289621462061 : Int) * (3645815208986647409967081 : Int) = (83880591286351262367721 : Int) * 1909401793491 * 1909401793491 := rfl
  have hBridge8 : (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) = N3.frac (83880591286351262367721) (3645815208986647409967081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F04LogY ^ 2) = (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) := pow_two q11EdgeS003G020082F04LogY
  have hBridge10 : (q11EdgeS003G020082F04LogY ^ 2) = N3.frac (83880591286351262367721) (3645815208986647409967081) := hBridge9.trans hBridge8
  have hInt11 : (176676427617264749570242654930663429646589284945139691286835567709821044729336743026569122706834721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (644129606876452367056312860723554707602733264867697756062308198777026122311967366771708305181351101225216005822336317819401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49504642984631617847226053263758637742237642791451491115335803492294013738984510593526613281 : Int) * (83880591286351262367721 : Int) * (644129606876452367056312860723554707602733264867697756062308198777026122311967366771708305181351101225216005822336317819401 : Int) = (4152478724970621034024076256968180112930115452887010569036321897967014466412935593624173329260567034562510384302601 : Int) * 176676427617264749570242654930663429646589284945139691286835567709821044729336743026569122706834721 * 3645815208986647409967081 := rfl
  have hBridge15 : (q11EdgeS003G020082F04LogP4 * (q11EdgeS003G020082F04LogY ^ 2)) = N3.frac (4152478724970621034024076256968180112930115452887010569036321897967014466412935593624173329260567034562510384302601) (644129606876452367056312860723554707602733264867697756062308198777026122311967366771708305181351101225216005822336317819401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (644129606876452367056312860723554707602733264867697756062308198777026122311967366771708305181351101225216005822336317819401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (644129606876452367056312860723554707602733264867697756062308198777026122311967366771708305181351101225216005822336317819401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4152478724970621034024076256968180112930115452887010569036321897967014466412935593624173329260567034562510384302601 : Int) * 644129606876452367056312860723554707602733264867697756062308198777026122311967366771708305181351101225216005822336317819401 = (4152478724970621034024076256968180112930115452887010569036321897967014466412935593624173329260567034562510384302601 : Int) * 644129606876452367056312860723554707602733264867697756062308198777026122311967366771708305181351101225216005822336317819401 := rfl
  have hBridge19 : (q11EdgeS003G020082F04LogP4 * (q11EdgeS003G020082F04LogY ^ 2)) = q11EdgeS003G020082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F04LogY ^ 2) 4 q11EdgeS003G020082F04LogP4 q11EdgeS003G020082F04LogP5 q11EdgeS003G020082F04LogP4_exact hBridge19
theorem q11EdgeS003G020082F04LogP6_exact : (q11EdgeS003G020082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G020082F04LogP6 := by
  have hBridge1 : q11EdgeS003G020082F04LogP6 = N3.frac (348312370754529674821412499905019727886466840355832339800684985569668184725961839110060737707646231817800335470536731666706667258598742321) (2348377517308760225209269435447636109509497374609529974282421034019877278251541613661912894679513449670351725738332595530613725680191355155113138481) := rfl
  have hBridge2 : q11EdgeS003G020082F04LogP5 = N3.frac (4152478724970621034024076256968180112930115452887010569036321897967014466412935593624173329260567034562510384302601) (644129606876452367056312860723554707602733264867697756062308198777026122311967366771708305181351101225216005822336317819401) := rfl
  have hBridge3 : q11EdgeS003G020082F04LogY = N3.frac (-289621462061) (1909401793491) := rfl
  have hInt4 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-289621462061 : Int) * (-289621462061 : Int) * (3645815208986647409967081 : Int) = (83880591286351262367721 : Int) * 1909401793491 * 1909401793491 := rfl
  have hBridge8 : (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) = N3.frac (83880591286351262367721) (3645815208986647409967081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F04LogY ^ 2) = (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) := pow_two q11EdgeS003G020082F04LogY
  have hBridge10 : (q11EdgeS003G020082F04LogY ^ 2) = N3.frac (83880591286351262367721) (3645815208986647409967081) := hBridge9.trans hBridge8
  have hInt11 : (644129606876452367056312860723554707602733264867697756062308198777026122311967366771708305181351101225216005822336317819401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2348377517308760225209269435447636109509497374609529974282421034019877278251541613661912894679513449670351725738332595530613725680191355155113138481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4152478724970621034024076256968180112930115452887010569036321897967014466412935593624173329260567034562510384302601 : Int) * (83880591286351262367721 : Int) * (2348377517308760225209269435447636109509497374609529974282421034019877278251541613661912894679513449670351725738332595530613725680191355155113138481 : Int) = (348312370754529674821412499905019727886466840355832339800684985569668184725961839110060737707646231817800335470536731666706667258598742321 : Int) * 644129606876452367056312860723554707602733264867697756062308198777026122311967366771708305181351101225216005822336317819401 * 3645815208986647409967081 := rfl
  have hBridge15 : (q11EdgeS003G020082F04LogP5 * (q11EdgeS003G020082F04LogY ^ 2)) = N3.frac (348312370754529674821412499905019727886466840355832339800684985569668184725961839110060737707646231817800335470536731666706667258598742321) (2348377517308760225209269435447636109509497374609529974282421034019877278251541613661912894679513449670351725738332595530613725680191355155113138481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2348377517308760225209269435447636109509497374609529974282421034019877278251541613661912894679513449670351725738332595530613725680191355155113138481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2348377517308760225209269435447636109509497374609529974282421034019877278251541613661912894679513449670351725738332595530613725680191355155113138481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (348312370754529674821412499905019727886466840355832339800684985569668184725961839110060737707646231817800335470536731666706667258598742321 : Int) * 2348377517308760225209269435447636109509497374609529974282421034019877278251541613661912894679513449670351725738332595530613725680191355155113138481 = (348312370754529674821412499905019727886466840355832339800684985569668184725961839110060737707646231817800335470536731666706667258598742321 : Int) * 2348377517308760225209269435447636109509497374609529974282421034019877278251541613661912894679513449670351725738332595530613725680191355155113138481 := rfl
  have hBridge19 : (q11EdgeS003G020082F04LogP5 * (q11EdgeS003G020082F04LogY ^ 2)) = q11EdgeS003G020082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F04LogY ^ 2) 5 q11EdgeS003G020082F04LogP5 q11EdgeS003G020082F04LogP6 q11EdgeS003G020082F04LogP5_exact hBridge19
def q11EdgeS003G020082F04LogPositive : QI := ⟨((529574324477 : Rat) / 137438953472), ((264787162245 : Rat) / 68719476736)⟩
theorem q11EdgeS003G020082F04LogPositive_exact : logPos q11EdgeS003G020082F04LogArgument q11EdgeS003G020082F04LogK = q11EdgeS003G020082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G020082F04LogArgument q11EdgeS003G020082F04LogK q11EdgeS003G020082F04LogDown q11EdgeS003G020082F04LogUp q11EdgeS003G020082F04LogY q11EdgeS003G020082F04LogH0 q11EdgeS003G020082F04LogP6 q11EdgeS003G020082F04LogPositive
    q11EdgeS003G020082F04LogDown_exact q11EdgeS003G020082F04LogUp_exact q11EdgeS003G020082F04LogY_exact q11EdgeS003G020082F04LogH0_exact q11EdgeS003G020082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F04LogDown = N3.frac (809890165715) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G020082F04LogUp = N3.frac (202472541429) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G020082F04LogY = N3.frac (-289621462061) (1909401793491) := rfl
  have hBridge7 : q11EdgeS003G020082F04LogH0 = N3.frac (83306152193241258131965563545850124931068727691824266101330279304520163930109280073693717069823373840717777980911143055186724) (82663299549144720438893483792856187475684102324687878694662885509718352363369145402369232498273391323902720747199827453489795) := rfl
  have hBridge8 : q11EdgeS003G020082F04LogP6 = N3.frac (348312370754529674821412499905019727886466840355832339800684985569668184725961839110060737707646231817800335470536731666706667258598742321) (2348377517308760225209269435447636109509497374609529974282421034019877278251541613661912894679513449670351725738332595530613725680191355155113138481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (809890165715 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 809890165714 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G020082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1909401793491 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1909401793490 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-289621462061 : Int) * 1 < (0 : Int) * 1909401793491 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289621462060 rfl
  have hBridge16 : q11EdgeS003G020082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G020082F04LogY) = N3.frac (289621462061) (1909401793491) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-289621462061) (1909401793491))
  have hInt18 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (82663299549144720438893483792856187475684102324687878694662885509718352363369145402369232498273391323902720747199827453489795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (157837452415020700901137022625592745499507756930915397986377561561889417712894544762575769372800375954702733892317886155859153959865924345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-289621462061 : Int) * (83306152193241258131965563545850124931068727691824266101330279304520163930109280073693717069823373840717777980911143055186724 : Int) * (157837452415020700901137022625592745499507756930915397986377561561889417712894544762575769372800375954702733892317886155859153959865924345 : Int) = (-24127249596882714982686972193852916591715631757381221784545595869224620123493645514447308162471918354780463792506677800569905414236878164 : Int) * 1909401793491 * 82663299549144720438893483792856187475684102324687878694662885509718352363369145402369232498273391323902720747199827453489795 := rfl
  have hBridge22 : (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogH0) = N3.frac (-24127249596882714982686972193852916591715631757381221784545595869224620123493645514447308162471918354780463792506677800569905414236878164) (157837452415020700901137022625592745499507756930915397986377561561889417712894544762575769372800375954702733892317886155859153959865924345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (157837452415020700901137022625592745499507756930915397986377561561889417712894544762575769372800375954702733892317886155859153959865924345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157837452415020700901137022625592745499507756930915397986377561561889417712894544762575769372800375954702733892317886155859153959865924345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-24127249596882714982686972193852916591715631757381221784545595869224620123493645514447308162471918354780463792506677800569905414236878164 : Int) * (157837452415020700901137022625592745499507756930915397986377561561889417712894544762575769372800375954702733892317886155859153959865924345 : Int) = (-48254499193765429965373944387705833183431263514762443569091191738449240246987291028894616324943836709560927585013355601139810828473756328 : Int) * 1 * 157837452415020700901137022625592745499507756930915397986377561561889417712894544762575769372800375954702733892317886155859153959865924345 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogH0)) = N3.frac (-48254499193765429965373944387705833183431263514762443569091191738449240246987291028894616324943836709560927585013355601139810828473756328) (157837452415020700901137022625592745499507756930915397986377561561889417712894544762575769372800375954702733892317886155859153959865924345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2348377517308760225209269435447636109509497374609529974282421034019877278251541613661912894679513449670351725738332595530613725680191355155113138481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4483996243343288669620264130841565437913767967377392418715377828111136400437213205761676709218882372455825947853559204074018938609698857425246775114639247427171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (289621462061 : Int) * (348312370754529674821412499905019727886466840355832339800684985569668184725961839110060737707646231817800335470536731666706667258598742321 : Int) * (4483996243343288669620264130841565437913767967377392418715377828111136400437213205761676709218882372455825947853559204074018938609698857425246775114639247427171 : Int) = (100878738071859982160188387291672837223526899719451239741660946849977986634968896467548241949400735238028670923953126613716022328252006525143816583581 : Int) * 1909401793491 * 2348377517308760225209269435447636109509497374609529974282421034019877278251541613661912894679513449670351725738332595530613725680191355155113138481 := rfl
  have hBridge32 : ((-q11EdgeS003G020082F04LogY) * q11EdgeS003G020082F04LogP6) = N3.frac (100878738071859982160188387291672837223526899719451239741660946849977986634968896467548241949400735238028670923953126613716022328252006525143816583581) (4483996243343288669620264130841565437913767967377392418715377828111136400437213205761676709218882372455825947853559204074018938609698857425246775114639247427171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1909401793491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-289621462061 : Int) * (-289621462061 : Int) * (3645815208986647409967081 : Int) = (83880591286351262367721 : Int) * 1909401793491 * 1909401793491 := rfl
  have hBridge37 : (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) = N3.frac (83880591286351262367721) (3645815208986647409967081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G020082F04LogY ^ 2) = (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogY) := pow_two q11EdgeS003G020082F04LogY
  have hBridge39 : (q11EdgeS003G020082F04LogY ^ 2) = N3.frac (83880591286351262367721) (3645815208986647409967081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3645815208986647409967081 - (83880591286351262367721 : Int) * 1) * (3645815208986647409967081 : Int) = (3561934617700296147599360 : Int) * 1 * 3645815208986647409967081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G020082F04LogY ^ 2)) = N3.frac (3561934617700296147599360) (3645815208986647409967081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4483996243343288669620264130841565437913767967377392418715377828111136400437213205761676709218882372455825947853559204074018938609698857425246775114639247427171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3645815208986647409967081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4380831317350795676762332619191040435023071779357776941069568040620423812963847502512381732436394956726495180322838702396261846954375479290713190943757707509760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3561934617700296147599360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (100878738071859982160188387291672837223526899719451239741660946849977986634968896467548241949400735238028670923953126613716022328252006525143816583581 : Int) * 3645815208986647409967081 * (4380831317350795676762332619191040435023071779357776941069568040620423812963847502512381732436394956726495180322838702396261846954375479290713190943757707509760 : Int) = (100878738071859982160188387291672837223526899719451239741660946849977986634968896467548241949400735238028670923953126613716022328252006525143816583581 : Int) * 4483996243343288669620264130841565437913767967377392418715377828111136400437213205761676709218882372455825947853559204074018938609698857425246775114639247427171 * (3561934617700296147599360 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G020082F04LogY) * q11EdgeS003G020082F04LogP6) / ((1 : Rat) - (q11EdgeS003G020082F04LogY ^ 2))) = N3.frac (100878738071859982160188387291672837223526899719451239741660946849977986634968896467548241949400735238028670923953126613716022328252006525143816583581) (4380831317350795676762332619191040435023071779357776941069568040620423812963847502512381732436394956726495180322838702396261846954375479290713190943757707509760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4380831317350795676762332619191040435023071779357776941069568040620423812963847502512381732436394956726495180322838702396261846954375479290713190943757707509760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2190415658675397838381166309595520217511535889678888470534784020310211906481923751256190866218197478363247590161419351198130923477187739645356595471878853754880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (100878738071859982160188387291672837223526899719451239741660946849977986634968896467548241949400735238028670923953126613716022328252006525143816583581 : Int) * (2190415658675397838381166309595520217511535889678888470534784020310211906481923751256190866218197478363247590161419351198130923477187739645356595471878853754880 : Int) = (100878738071859982160188387291672837223526899719451239741660946849977986634968896467548241949400735238028670923953126613716022328252006525143816583581 : Int) * 1 * 4380831317350795676762332619191040435023071779357776941069568040620423812963847502512381732436394956726495180322838702396261846954375479290713190943757707509760 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G020082F04LogY) * q11EdgeS003G020082F04LogP6) / ((1 : Rat) - (q11EdgeS003G020082F04LogY ^ 2)))) = N3.frac (100878738071859982160188387291672837223526899719451239741660946849977986634968896467548241949400735238028670923953126613716022328252006525143816583581) (2190415658675397838381166309595520217511535889678888470534784020310211906481923751256190866218197478363247590161419351198130923477187739645356595471878853754880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G020082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G020082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G020082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G020082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((202472541429 : Int) * 1099511627776 - (809890165715 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G020082F04LogUp - q11EdgeS003G020082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (809890165715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (809890165715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (809890165715 : Int) = (1 : Int) * 1099511627776 * (809890165715 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G020082F04LogUp - q11EdgeS003G020082F04LogDown) / q11EdgeS003G020082F04LogDown) = N3.frac (1) (809890165715) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (157837452415020700901137022625592745499507756930915397986377561561889417712894544762575769372800375954702733892317886155859153959865924345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2190415658675397838381166309595520217511535889678888470534784020310211906481923751256190866218197478363247590161419351198130923477187739645356595471878853754880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (168662005718005633555349805838855056748388263505274412231178369563886316799108128846726696698801205833970064442429290042256081107743455952692457851334671739125760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-48254499193765429965373944387705833183431263514762443569091191738449240246987291028894616324943836709560927585013355601139810828473756328 : Int) * 2190415658675397838381166309595520217511535889678888470534784020310211906481923751256190866218197478363247590161419351198130923477187739645356595471878853754880 - (100878738071859982160188387291672837223526899719451239741660946849977986634968896467548241949400735238028670923953126613716022328252006525143816583581 : Int) * 157837452415020700901137022625592745499507756930915397986377561561889417712894544762575769372800375954702733892317886155859153959865924345) * (168662005718005633555349805838855056748388263505274412231178369563886316799108128846726696698801205833970064442429290042256081107743455952692457851334671739125760 : Int) = (-51563811349186897469918693884652678182010905908995110639139583270582172940469822947474428837807506866821913287921296263985603431799575244869668354816863519560761 : Int) * 157837452415020700901137022625592745499507756930915397986377561561889417712894544762575769372800375954702733892317886155859153959865924345 * 2190415658675397838381166309595520217511535889678888470534784020310211906481923751256190866218197478363247590161419351198130923477187739645356595471878853754880 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082F04LogY) * q11EdgeS003G020082F04LogP6) / ((1 : Rat) - (q11EdgeS003G020082F04LogY ^ 2))))) = N3.frac (-51563811349186897469918693884652678182010905908995110639139583270582172940469822947474428837807506866821913287921296263985603431799575244869668354816863519560761) (168662005718005633555349805838855056748388263505274412231178369563886316799108128846726696698801205833970064442429290042256081107743455952692457851334671739125760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G020082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (168662005718005633555349805838855056748388263505274412231178369563886316799108128846726696698801205833970064442429290042256081107743455952692457851334671739125760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (16084862300682605128798466285596376108969522810485306952588879543675071411047757038757962865715141852757460064166001323915107832693429560918088708051173376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-51563811349186897469918693884652678182010905908995110639139583270582172940469822947474428837807506866821913287921296263985603431799575244869668354816863519560761 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 168662005718005633555349805838855056748388263505274412231178369563886316799108128846726696698801205833970064442429290042256081107743455952692457851334671739125760) * (16084862300682605128798466285596376108969522810485306952588879543675071411047757038757962865715141852757460064166001323915107832693429560918088708051173376000000000000000000000 : Int) = (61977553466504953111655119273723946843905665245592145337402958391221189300410092092339674078698195043901519667650027444034069794600548814893705405734614481782005193371791375127 : Int) * 168662005718005633555349805838855056748388263505274412231178369563886316799108128846726696698801205833970064442429290042256081107743455952692457851334671739125760 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082F04LogY) * q11EdgeS003G020082F04LogP6) / ((1 : Rat) - (q11EdgeS003G020082F04LogY ^ 2))))) + ((q11EdgeS003G020082F04LogK : Rat) * L2.lo)) = N3.frac (61977553466504953111655119273723946843905665245592145337402958391221189300410092092339674078698195043901519667650027444034069794600548814893705405734614481782005193371791375127) (16084862300682605128798466285596376108969522810485306952588879543675071411047757038757962865715141852757460064166001323915107832693429560918088708051173376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (157837452415020700901137022625592745499507756930915397986377561561889417712894544762575769372800375954702733892317886155859153959865924345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2190415658675397838381166309595520217511535889678888470534784020310211906481923751256190866218197478363247590161419351198130923477187739645356595471878853754880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (168662005718005633555349805838855056748388263505274412231178369563886316799108128846726696698801205833970064442429290042256081107743455952692457851334671739125760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-48254499193765429965373944387705833183431263514762443569091191738449240246987291028894616324943836709560927585013355601139810828473756328 : Int) * 2190415658675397838381166309595520217511535889678888470534784020310211906481923751256190866218197478363247590161419351198130923477187739645356595471878853754880 + (100878738071859982160188387291672837223526899719451239741660946849977986634968896467548241949400735238028670923953126613716022328252006525143816583581 : Int) * 157837452415020700901137022625592745499507756930915397986377561561889417712894544762575769372800375954702733892317886155859153959865924345) * (168662005718005633555349805838855056748388263505274412231178369563886316799108128846726696698801205833970064442429290042256081107743455952692457851334671739125760 : Int) = (-51563811333651571806852256631983666539093288976571968082344092350366387125573213005689218781805077606614200061264880941696821933287307806318859349944715765689287 : Int) * 157837452415020700901137022625592745499507756930915397986377561561889417712894544762575769372800375954702733892317886155859153959865924345 * 2190415658675397838381166309595520217511535889678888470534784020310211906481923751256190866218197478363247590161419351198130923477187739645356595471878853754880 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082F04LogY) * q11EdgeS003G020082F04LogP6) / ((1 : Rat) - (q11EdgeS003G020082F04LogY ^ 2))))) = N3.frac (-51563811333651571806852256631983666539093288976571968082344092350366387125573213005689218781805077606614200061264880941696821933287307806318859349944715765689287) (168662005718005633555349805838855056748388263505274412231178369563886316799108128846726696698801205833970064442429290042256081107743455952692457851334671739125760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (168662005718005633555349805838855056748388263505274412231178369563886316799108128846726696698801205833970064442429290042256081107743455952692457851334671739125760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (809890165715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (168662005718005633555349805838855056748388263505274412231178369563886316799108128846726696698801205833970064442429290042256081107743455952692457851334671739125760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-51563811333651571806852256631983666539093288976571968082344092350366387125573213005689218781805077606614200061264880941696821933287307806318859349944715765689287 : Int) * 809890165715 + (1 : Int) * 168662005718005633555349805838855056748388263505274412231178369563886316799108128846726696698801205833970064442429290042256081107743455952692457851334671739125760) * (168662005718005633555349805838855056748388263505274412231178369563886316799108128846726696698801205833970064442429290042256081107743455952692457851334671739125760 : Int) = (-51563811333443318869777629008191011821737748631370743275908273148105093287109251386526482596281241391058652091730328974115854169316666021986616495563172785761223 : Int) * 168662005718005633555349805838855056748388263505274412231178369563886316799108128846726696698801205833970064442429290042256081107743455952692457851334671739125760 * 809890165715 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082F04LogY) * q11EdgeS003G020082F04LogP6) / ((1 : Rat) - (q11EdgeS003G020082F04LogY ^ 2))))) + ((q11EdgeS003G020082F04LogUp - q11EdgeS003G020082F04LogDown) / q11EdgeS003G020082F04LogDown)) = N3.frac (-51563811333443318869777629008191011821737748631370743275908273148105093287109251386526482596281241391058652091730328974115854169316666021986616495563172785761223) (168662005718005633555349805838855056748388263505274412231178369563886316799108128846726696698801205833970064442429290042256081107743455952692457851334671739125760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G020082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (168662005718005633555349805838855056748388263505274412231178369563886316799108128846726696698801205833970064442429290042256081107743455952692457851334671739125760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (16084862300682605128798466285596376108969522810485306952588879543675071411047757038757962865715141852757460064166001323915107832693429560918088708051173376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-51563811333443318869777629008191011821737748631370743275908273148105093287109251386526482596281241391058652091730328974115854169316666021986616495563172785761223 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 168662005718005633555349805838855056748388263505274412231178369563886316799108128846726696698801205833970064442429290042256081107743455952692457851334671739125760) * (16084862300682605128798466285596376108969522810485306952588879543675071411047757038757962865715141852757460064166001323915107832693429560918088708051173376000000000000000000000 : Int) = (61977553468006377767679388083115893651920082523181704673466499775299093632260872748995106221177225104559366249717877034800363286835492678107872842897028219032876160007305446633 : Int) * 168662005718005633555349805838855056748388263505274412231178369563886316799108128846726696698801205833970064442429290042256081107743455952692457851334671739125760 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082F04LogY) * q11EdgeS003G020082F04LogP6) / ((1 : Rat) - (q11EdgeS003G020082F04LogY ^ 2))))) + ((q11EdgeS003G020082F04LogUp - q11EdgeS003G020082F04LogDown) / q11EdgeS003G020082F04LogDown)) + ((q11EdgeS003G020082F04LogK : Rat) * L2.hi)) = N3.frac (61977553468006377767679388083115893651920082523181704673466499775299093632260872748995106221177225104559366249717877034800363286835492678107872842897028219032876160007305446633) (16084862300682605128798466285596376108969522810485306952588879543675071411047757038757962865715141852757460064166001323915107832693429560918088708051173376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (16084862300682605128798466285596376108969522810485306952588879543675071411047757038757962865715141852757460064166001323915107832693429560918088708051173376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4236594595816 : Int) * 16084862300682605128798466285596376108969522810485306952588879543675071411047757038757962865715141852757460064166001323915107832693429560918088708051173376000000000000000000000 ≤ (61977553466504953111655119273723946843905665245592145337402958391221189300410092092339674078698195043901519667650027444034069794600548814893705405734614481782005193371791375127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14495152818609575228765835719961516018779153317916712017208392233725992096300012848787078279198765993838399659925656717367441890089363106181999992695032533503980826965208727552 rfl
  have hInt115 : (61977553466504953111655119273723946843905665245592145337402958391221189300410092092339674078698195043901519667650027444034069794600548814893705405734614481782005193371791375127 : Int) * 1099511627776 < ((4236594595816 : Int)+1) * 16084862300682605128798466285596376108969522810485306952588879543675071411047757038757962865715141852757460064166001323915107832693429560918088708051173376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1589709482073029900032630565634860090190369492568594935380487309949079314747744189970884586516375858919060404240344606547665942604066454736088715356140842496019173034791272447 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082F04LogY) * q11EdgeS003G020082F04LogP6) / ((1 : Rat) - (q11EdgeS003G020082F04LogY ^ 2))))) + ((q11EdgeS003G020082F04LogK : Rat) * L2.lo))) = N3.frac (4236594595816) 1099511627776 := root129_rdn_cert (4236594595816 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (16084862300682605128798466285596376108969522810485306952588879543675071411047757038757962865715141852757460064166001323915107832693429560918088708051173376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4236594595920 : Int)-1) * 16084862300682605128798466285596376108969522810485306952588879543675071411047757038757962865715141852757460064166001323915107832693429560918088708051173376000000000000000000000 < (61977553468006377767679388083115893651920082523181704673466499775299093632260872748995106221177225104559366249717877034800363286835492678107872842897028219032876160007305446633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8588203376565930137248719969074080153513135055692303275190399943247159293929400786546401050084067996119288670210337195510078393257244470678585793312878604656643679080528478207 rfl
  have hInt119 : (61977553468006377767679388083115893651920082523181704673466499775299093632260872748995106221177225104559366249717877034800363286835492678107872842897028219032876160007305446633 : Int) * 1099511627776 ≤ (4236594595920 : Int) * 16084862300682605128798466285596376108969522810485306952588879543675071411047757038757962865715141852757460064166001323915107832693429560918088708051173376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7496658924116674991549746316522295955456387754793003677398479600427912117118356252211561815631073856638171393955664128405029439436185090239502914738294771343356320919471521792 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082F04LogY) * q11EdgeS003G020082F04LogP6) / ((1 : Rat) - (q11EdgeS003G020082F04LogY ^ 2))))) + ((q11EdgeS003G020082F04LogUp - q11EdgeS003G020082F04LogDown) / q11EdgeS003G020082F04LogDown)) + ((q11EdgeS003G020082F04LogK : Rat) * L2.hi))) = N3.frac (4236594595920) 1099511627776 := root129_rup_cert (4236594595920 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G020082F04LogPositive.lo = N3.frac (529574324477) (137438953472) := rfl
  have hBridge122 : q11EdgeS003G020082F04LogPositive.hi = N3.frac (264787162245) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4236594595816 : Int) * 137438953472 = (529574324477 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082F04LogY) * q11EdgeS003G020082F04LogP6) / ((1 : Rat) - (q11EdgeS003G020082F04LogY ^ 2))))) + ((q11EdgeS003G020082F04LogK : Rat) * L2.lo))) = q11EdgeS003G020082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4236594595920 : Int) * 68719476736 = (264787162245 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G020082F04LogY * q11EdgeS003G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082F04LogY) * q11EdgeS003G020082F04LogP6) / ((1 : Rat) - (q11EdgeS003G020082F04LogY ^ 2))))) + ((q11EdgeS003G020082F04LogUp - q11EdgeS003G020082F04LogDown) / q11EdgeS003G020082F04LogDown)) + ((q11EdgeS003G020082F04LogK : Rat) * L2.hi))) = q11EdgeS003G020082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G020082F04LogValue : QI := ⟨((529574324477 : Rat) / 137438953472), ((264787162245 : Rat) / 68719476736)⟩
theorem q11EdgeS003G020082F04LogValue_exact : logI q11EdgeS003G020082F04LogArgument = q11EdgeS003G020082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G020082F04LogArgument q11EdgeS003G020082F04LogK q11EdgeS003G020082F04LogPositive q11EdgeS003G020082F04LogValue q11EdgeS003G020082F04LogK_exact q11EdgeS003G020082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F04LogArgument = N3.frac (76465647379427534925644849852766405095194361) (1622034535864611819557033574258384025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1622034535864611819557033574258384025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1622034535864611819557033574258384024999999 rfl
  have hInt7 : (0 : Int) * 1622034535864611819557033574258384025000000 < (76465647379427534925644849852766405095194361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76465647379427534925644849852766405095194360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G020082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082F04LogPositive.lo = N3.frac (529574324477) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G020082F04LogPositive.hi = N3.frac (264787162245) (68719476736) := rfl
  have hBridge11 : q11EdgeS003G020082F04LogValue.lo = N3.frac (529574324477) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G020082F04LogValue.hi = N3.frac (264787162245) (68719476736) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (529574324477 : Int) * 137438953472 = (529574324477 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G020082F04LogPositive.lo = q11EdgeS003G020082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (264787162245 : Int) * 68719476736 = (264787162245 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS003G020082F04LogPositive.hi = q11EdgeS003G020082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G020082F04AtanMagnitude : Rat := ((8735616986642106569269 : Rat) / 393247049725000000000)
def q11EdgeS003G020082F04AtanReduced : Rat := ((393247049725000000000 : Rat) / 8735616986642106569269)
def q11EdgeS003G020082F04AtanRatio : Rat := ((393247049725000000000 : Rat) / 8735616986642106569269)
def q11EdgeS003G020082F04AtanDown : Rat := ((49496183775 : Rat) / 1099511627776)
def q11EdgeS003G020082F04AtanUp : Rat := ((1546755743 : Rat) / 34359738368)
def q11EdgeS003G020082F04AtanIndex : Nat := 0
theorem q11EdgeS003G020082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G020082F04AtanArgument = q11EdgeS003G020082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G020082F04AtanArgument = N3.frac (8735616986642106569269) (393247049725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (0 : Int) * 393247049725000000000 ≤ (8735616986642106569269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8735616986642106569269 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G020082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G020082F04AtanMagnitude = N3.frac (8735616986642106569269) (393247049725000000000) := rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8735616986642106569269 : Int) * 393247049725000000000 = (8735616986642106569269 : Int) * 393247049725000000000 := rfl
  have hBridge11 : q11EdgeS003G020082F04AtanArgument = q11EdgeS003G020082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G020082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G020082F04AtanMagnitude = q11EdgeS003G020082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G020082F04AtanMagnitude = N3.frac (8735616986642106569269) (393247049725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (1 : Int) * 393247049725000000000 < (8735616986642106569269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8342369936917106569268 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G020082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8735616986642106569269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8735616986642106569269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 393247049725000000000 * (8735616986642106569269 : Int) = (393247049725000000000 : Int) * 1 * (8735616986642106569269 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G020082F04AtanMagnitude) = N3.frac (393247049725000000000) (8735616986642106569269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G020082F04AtanReduced = N3.frac (393247049725000000000) (8735616986642106569269) := rfl
  have hInt14 : (8735616986642106569269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8735616986642106569269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (393247049725000000000 : Int) * 8735616986642106569269 = (393247049725000000000 : Int) * 8735616986642106569269 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G020082F04AtanMagnitude) = q11EdgeS003G020082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G020082F04AtanIndex_exact : atIdx q11EdgeS003G020082F04AtanReduced = q11EdgeS003G020082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G020082F04AtanReduced = N3.frac (393247049725000000000) (8735616986642106569269) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8735616986642106569269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8735616986642106569268 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (393247049725000000000 : Int) * 8 < (1 : Int) * 8735616986642106569269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5589640588842106569268 rfl
  have hBridge13 : q11EdgeS003G020082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G020082F04AtanIndex]
theorem q11EdgeS003G020082F04AtanRatio_exact : (q11EdgeS003G020082F04AtanReduced - (q11EdgeS003G020082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G020082F04AtanReduced * ((q11EdgeS003G020082F04AtanIndex : Rat) / 4)) = q11EdgeS003G020082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G020082F04AtanReduced = N3.frac (393247049725000000000) (8735616986642106569269) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G020082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G020082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G020082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G020082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8735616986642106569269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8735616986642106569269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((393247049725000000000 : Int) * 1 - (0 : Int) * 8735616986642106569269) * (8735616986642106569269 : Int) = (393247049725000000000 : Int) * 8735616986642106569269 * 1 := rfl
  have hBridge16 : (q11EdgeS003G020082F04AtanReduced - ((q11EdgeS003G020082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (393247049725000000000) (8735616986642106569269) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8735616986642106569269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (393247049725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8735616986642106569269 * 1 := rfl
  have hBridge22 : (q11EdgeS003G020082F04AtanReduced * ((q11EdgeS003G020082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G020082F04AtanReduced * ((q11EdgeS003G020082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8735616986642106569269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8735616986642106569269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (393247049725000000000 : Int) * 1 * (8735616986642106569269 : Int) = (393247049725000000000 : Int) * 8735616986642106569269 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082F04AtanReduced - ((q11EdgeS003G020082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082F04AtanReduced * ((q11EdgeS003G020082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (393247049725000000000) (8735616986642106569269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G020082F04AtanRatio = N3.frac (393247049725000000000) (8735616986642106569269) := rfl
  have hInt35 : (8735616986642106569269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8735616986642106569269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (393247049725000000000 : Int) * 8735616986642106569269 = (393247049725000000000 : Int) * 8735616986642106569269 := rfl
  have hBridge38 : ((q11EdgeS003G020082F04AtanReduced - ((q11EdgeS003G020082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082F04AtanReduced * ((q11EdgeS003G020082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G020082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G020082F04AtanDown_exact : rdn q11EdgeS003G020082F04AtanRatio = q11EdgeS003G020082F04AtanDown := by
  have hBridge1 : q11EdgeS003G020082F04AtanRatio = N3.frac (393247049725000000000) (8735616986642106569269) := rfl
  have hInt2 : 0 < (8735616986642106569269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (49496183775 : Int) * 8735616986642106569269 ≤ (393247049725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2394936255926808589525 rfl
  have hInt4 : (393247049725000000000 : Int) * 1099511627776 < ((49496183775 : Int)+1) * 8735616986642106569269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6340680730715297979743 rfl
  have hBridge5 : (rdn q11EdgeS003G020082F04AtanRatio) = N3.frac (49496183775) 1099511627776 := root129_rdn_cert (49496183775 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082F04AtanDown = N3.frac (49496183775) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49496183775 : Int) * 1099511627776 = (49496183775 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G020082F04AtanRatio) = q11EdgeS003G020082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G020082F04AtanUp_exact : rup q11EdgeS003G020082F04AtanRatio = q11EdgeS003G020082F04AtanUp := by
  have hBridge1 : q11EdgeS003G020082F04AtanRatio = N3.frac (393247049725000000000) (8735616986642106569269) := rfl
  have hInt2 : 0 < (8735616986642106569269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((49496183776 : Int)-1) * 8735616986642106569269 < (393247049725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2394936255926808589524 rfl
  have hInt4 : (393247049725000000000 : Int) * 1099511627776 ≤ (49496183776 : Int) * 8735616986642106569269 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6340680730715297979744 rfl
  have hBridge5 : (rup q11EdgeS003G020082F04AtanRatio) = N3.frac (49496183776) 1099511627776 := root129_rup_cert (49496183776 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082F04AtanUp = N3.frac (1546755743) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49496183776 : Int) * 34359738368 = (1546755743 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G020082F04AtanRatio) = q11EdgeS003G020082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G020082F04AtanH0 : Rat := ((198699092705567255932517070619850134712255572078458721728484232262790691741015233653482669857675695254561377416502829515577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS003G020082F04AtanH1 : Rat := ((164271311790280983724830516298400235078668033875892228293228074521989124791644991067241521918387477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS003G020082F04AtanH2 : Rat := ((135850606787766314425709035291618316872287827281410157479392512089730750877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G020082F04AtanH3 : Rat := ((16051220917080519591098824365297010513691596127111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G020082F04AtanH4 : Rat := ((13276135165886323762512311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G020082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082F04AtanP1 : Rat := ((2449872208288573250625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G020082F04AtanP2 : Rat := ((6001873836944730437440086780976279062890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G020082F04AtanP3 : Rat := ((14703823910785198973704433350618433229496443591445476465087890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G020082F04AtanP4 : Rat := ((36022489554601660685981498936047721411408644620602284698197276105513596923980712890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G020082F04AtanP5 : Rat := ((88250496033184033931608799096781830564121842544776847041809795572860721713463336388258646583652496337890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G020082F04AtanP6 : Rat := ((216202437599378542987941954175955959029617960798527410731307509062206389172063119739787590589302042635927671384871006011962890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G020082F04AtanH6_exact : hsum (-q11EdgeS003G020082F04AtanDown ^ 2) 6 0 = q11EdgeS003G020082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G020082F04AtanDown = N3.frac (49496183775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49496183775 : Int) * (49496183775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2449872208288573250625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F04AtanDown ^ 2) = (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) := pow_two q11EdgeS003G020082F04AtanDown
  have hBridge8 : (q11EdgeS003G020082F04AtanDown ^ 2) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F04AtanDown ^ 2)) = N3.frac (-2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G020082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G020082F04AtanH5_exact : hsum (-q11EdgeS003G020082F04AtanDown ^ 2) 5 1 = q11EdgeS003G020082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G020082F04AtanDown = N3.frac (49496183775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49496183775 : Int) * (49496183775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2449872208288573250625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F04AtanDown ^ 2) = (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) := pow_two q11EdgeS003G020082F04AtanDown
  have hBridge8 : (q11EdgeS003G020082F04AtanDown ^ 2) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F04AtanDown ^ 2)) = N3.frac (-2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2449872208288573250625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F04AtanDown ^ 2)) * q11EdgeS003G020082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082F04AtanDown ^ 2)) * q11EdgeS003G020082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082F04AtanDown ^ 2)) * q11EdgeS003G020082F04AtanH6)) = q11EdgeS003G020082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F04AtanDown ^ 2) 5 0 q11EdgeS003G020082F04AtanH6 q11EdgeS003G020082F04AtanH5 q11EdgeS003G020082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ccd6fe2848b1fa98 : q11EdgeS003G020082F04AtanH4 = N3.frac (13276135165886323762512311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G020082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F04AtanH4_exact : hsum (-q11EdgeS003G020082F04AtanDown ^ 2) 4 2 = q11EdgeS003G020082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G020082F04AtanDown = N3.frac (49496183775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49496183775 : Int) * (49496183775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2449872208288573250625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F04AtanDown ^ 2) = (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) := pow_two q11EdgeS003G020082F04AtanDown
  have hBridge8 : (q11EdgeS003G020082F04AtanDown ^ 2) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F04AtanDown ^ 2)) = N3.frac (-2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F04AtanH4 = N3.frac (13276135165886323762512311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ccd6fe2848b1fa98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2449872208288573250625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2449872208288573250625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F04AtanDown ^ 2)) * q11EdgeS003G020082F04AtanH5) = N3.frac (-2449872208288573250625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2449872208288573250625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13276135165886323762512311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082F04AtanDown ^ 2)) * q11EdgeS003G020082F04AtanH5)) = N3.frac (13276135165886323762512311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13276135165886323762512311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13276135165886323762512311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082F04AtanDown ^ 2)) * q11EdgeS003G020082F04AtanH5)) = q11EdgeS003G020082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F04AtanDown ^ 2) 4 1 q11EdgeS003G020082F04AtanH5 q11EdgeS003G020082F04AtanH4 q11EdgeS003G020082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a9030d8903d5b86e : q11EdgeS003G020082F04AtanH3 = N3.frac (16051220917080519591098824365297010513691596127111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G020082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F04AtanH3_exact : hsum (-q11EdgeS003G020082F04AtanDown ^ 2) 3 3 = q11EdgeS003G020082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G020082F04AtanDown = N3.frac (49496183775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49496183775 : Int) * (49496183775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2449872208288573250625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F04AtanDown ^ 2) = (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) := pow_two q11EdgeS003G020082F04AtanDown
  have hBridge8 : (q11EdgeS003G020082F04AtanDown ^ 2) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F04AtanDown ^ 2)) = N3.frac (-2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F04AtanH3 = N3.frac (16051220917080519591098824365297010513691596127111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9030d8903d5b86e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F04AtanH4 = N3.frac (13276135165886323762512311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ccd6fe2848b1fa98
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2449872208288573250625 : Int) * (13276135165886323762512311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-3613870508487501305958399226014671789094549375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F04AtanDown ^ 2)) * q11EdgeS003G020082F04AtanH4) = N3.frac (-3613870508487501305958399226014671789094549375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-3613870508487501305958399226014671789094549375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16051220917080519591098824365297010513691596127111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082F04AtanDown ^ 2)) * q11EdgeS003G020082F04AtanH4)) = N3.frac (16051220917080519591098824365297010513691596127111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16051220917080519591098824365297010513691596127111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16051220917080519591098824365297010513691596127111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082F04AtanDown ^ 2)) * q11EdgeS003G020082F04AtanH4)) = q11EdgeS003G020082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F04AtanDown ^ 2) 3 2 q11EdgeS003G020082F04AtanH4 q11EdgeS003G020082F04AtanH3 q11EdgeS003G020082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_00538fce2730aca3 : q11EdgeS003G020082F04AtanH2 = N3.frac (135850606787766314425709035291618316872287827281410157479392512089730750877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G020082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F04AtanH2_exact : hsum (-q11EdgeS003G020082F04AtanDown ^ 2) 2 4 = q11EdgeS003G020082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G020082F04AtanDown = N3.frac (49496183775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49496183775 : Int) * (49496183775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2449872208288573250625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F04AtanDown ^ 2) = (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) := pow_two q11EdgeS003G020082F04AtanDown
  have hBridge8 : (q11EdgeS003G020082F04AtanDown ^ 2) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F04AtanDown ^ 2)) = N3.frac (-2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F04AtanH2 = N3.frac (135850606787766314425709035291618316872287827281410157479392512089730750877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_00538fce2730aca3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F04AtanH3 = N3.frac (16051220917080519591098824365297010513691596127111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9030d8903d5b86e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2449872208288573250625 : Int) * (16051220917080519591098824365297010513691596127111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-39323440033855790440974453117281769285686555602500459194233081960194375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F04AtanDown ^ 2)) * q11EdgeS003G020082F04AtanH3) = N3.frac (-39323440033855790440974453117281769285686555602500459194233081960194375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-39323440033855790440974453117281769285686555602500459194233081960194375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135850606787766314425709035291618316872287827281410157479392512089730750877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082F04AtanDown ^ 2)) * q11EdgeS003G020082F04AtanH3)) = N3.frac (135850606787766314425709035291618316872287827281410157479392512089730750877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135850606787766314425709035291618316872287827281410157479392512089730750877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135850606787766314425709035291618316872287827281410157479392512089730750877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082F04AtanDown ^ 2)) * q11EdgeS003G020082F04AtanH3)) = q11EdgeS003G020082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F04AtanDown ^ 2) 2 3 q11EdgeS003G020082F04AtanH3 q11EdgeS003G020082F04AtanH2 q11EdgeS003G020082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9af8b87b70d446ad : q11EdgeS003G020082F04AtanH1 = N3.frac (164271311790280983724830516298400235078668033875892228293228074521989124791644991067241521918387477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G020082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F04AtanH1_exact : hsum (-q11EdgeS003G020082F04AtanDown ^ 2) 1 5 = q11EdgeS003G020082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G020082F04AtanDown = N3.frac (49496183775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49496183775 : Int) * (49496183775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2449872208288573250625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F04AtanDown ^ 2) = (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) := pow_two q11EdgeS003G020082F04AtanDown
  have hBridge8 : (q11EdgeS003G020082F04AtanDown ^ 2) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F04AtanDown ^ 2)) = N3.frac (-2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F04AtanH1 = N3.frac (164271311790280983724830516298400235078668033875892228293228074521989124791644991067241521918387477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9af8b87b70d446ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F04AtanH2 = N3.frac (135850606787766314425709035291618316872287827281410157479392512089730750877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_00538fce2730aca3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2449872208288573250625 : Int) * (135850606787766314425709035291618316872287827281410157479392512089730750877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-66563325209697539862051692218425915246738115190011664231376426773931364488110428175519591909625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F04AtanDown ^ 2)) * q11EdgeS003G020082F04AtanH2) = N3.frac (-66563325209697539862051692218425915246738115190011664231376426773931364488110428175519591909625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-66563325209697539862051692218425915246738115190011664231376426773931364488110428175519591909625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164271311790280983724830516298400235078668033875892228293228074521989124791644991067241521918387477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082F04AtanDown ^ 2)) * q11EdgeS003G020082F04AtanH2)) = N3.frac (164271311790280983724830516298400235078668033875892228293228074521989124791644991067241521918387477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164271311790280983724830516298400235078668033875892228293228074521989124791644991067241521918387477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164271311790280983724830516298400235078668033875892228293228074521989124791644991067241521918387477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082F04AtanDown ^ 2)) * q11EdgeS003G020082F04AtanH2)) = q11EdgeS003G020082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F04AtanDown ^ 2) 1 4 q11EdgeS003G020082F04AtanH2 q11EdgeS003G020082F04AtanH1 q11EdgeS003G020082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1b45f34eb262b4b8 : q11EdgeS003G020082F04AtanH0 = N3.frac (198699092705567255932517070619850134712255572078458721728484232262790691741015233653482669857675695254561377416502829515577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G020082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F04AtanH0_exact : hsum (-q11EdgeS003G020082F04AtanDown ^ 2) 0 6 = q11EdgeS003G020082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G020082F04AtanDown = N3.frac (49496183775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49496183775 : Int) * (49496183775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2449872208288573250625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F04AtanDown ^ 2) = (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) := pow_two q11EdgeS003G020082F04AtanDown
  have hBridge8 : (q11EdgeS003G020082F04AtanDown ^ 2) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F04AtanDown ^ 2)) = N3.frac (-2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F04AtanH0 = N3.frac (198699092705567255932517070619850134712255572078458721728484232262790691741015233653482669857675695254561377416502829515577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1b45f34eb262b4b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F04AtanH1 = N3.frac (164271311790280983724830516298400235078668033875892228293228074521989124791644991067241521918387477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9af8b87b70d446ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2449872208288573250625 : Int) * (164271311790280983724830516298400235078668033875892228293228074521989124791644991067241521918387477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-134147907124705470988705624381779611131773969391488759476538190839175154281538333000022344894917766003166825398727474375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F04AtanDown ^ 2)) * q11EdgeS003G020082F04AtanH1) = N3.frac (-134147907124705470988705624381779611131773969391488759476538190839175154281538333000022344894917766003166825398727474375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-134147907124705470988705624381779611131773969391488759476538190839175154281538333000022344894917766003166825398727474375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198699092705567255932517070619850134712255572078458721728484232262790691741015233653482669857675695254561377416502829515577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082F04AtanDown ^ 2)) * q11EdgeS003G020082F04AtanH1)) = N3.frac (198699092705567255932517070619850134712255572078458721728484232262790691741015233653482669857675695254561377416502829515577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198699092705567255932517070619850134712255572078458721728484232262790691741015233653482669857675695254561377416502829515577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198699092705567255932517070619850134712255572078458721728484232262790691741015233653482669857675695254561377416502829515577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082F04AtanDown ^ 2)) * q11EdgeS003G020082F04AtanH1)) = q11EdgeS003G020082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F04AtanDown ^ 2) 0 5 q11EdgeS003G020082F04AtanH1 q11EdgeS003G020082F04AtanH0 q11EdgeS003G020082F04AtanH1_exact hBridge33
theorem q11EdgeS003G020082F04AtanP0_exact : (q11EdgeS003G020082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G020082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G020082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2435be52c17c8128 : q11EdgeS003G020082F04AtanP1 = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G020082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F04AtanP1_exact : (q11EdgeS003G020082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G020082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G020082F04AtanP1 = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2435be52c17c8128
  have hBridge2 : q11EdgeS003G020082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082F04AtanDown = N3.frac (49496183775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49496183775 : Int) * (49496183775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2449872208288573250625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F04AtanDown ^ 2) = (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) := pow_two q11EdgeS003G020082F04AtanDown
  have hBridge10 : (q11EdgeS003G020082F04AtanDown ^ 2) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2449872208288573250625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2449872208288573250625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F04AtanP0 * (q11EdgeS003G020082F04AtanDown ^ 2)) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2449872208288573250625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2449872208288573250625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F04AtanP0 * (q11EdgeS003G020082F04AtanDown ^ 2)) = q11EdgeS003G020082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F04AtanDown ^ 2) 0 q11EdgeS003G020082F04AtanP0 q11EdgeS003G020082F04AtanP1 q11EdgeS003G020082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6900a6cf77a489d7 : q11EdgeS003G020082F04AtanP2 = N3.frac (6001873836944730437440086780976279062890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G020082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F04AtanP2_exact : (q11EdgeS003G020082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G020082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G020082F04AtanP2 = N3.frac (6001873836944730437440086780976279062890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6900a6cf77a489d7
  have hBridge2 : q11EdgeS003G020082F04AtanP1 = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2435be52c17c8128
  have hBridge3 : q11EdgeS003G020082F04AtanDown = N3.frac (49496183775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49496183775 : Int) * (49496183775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2449872208288573250625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F04AtanDown ^ 2) = (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) := pow_two q11EdgeS003G020082F04AtanDown
  have hBridge10 : (q11EdgeS003G020082F04AtanDown ^ 2) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2449872208288573250625 : Int) * (2449872208288573250625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6001873836944730437440086780976279062890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F04AtanP1 * (q11EdgeS003G020082F04AtanDown ^ 2)) = N3.frac (6001873836944730437440086780976279062890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6001873836944730437440086780976279062890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6001873836944730437440086780976279062890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F04AtanP1 * (q11EdgeS003G020082F04AtanDown ^ 2)) = q11EdgeS003G020082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F04AtanDown ^ 2) 1 q11EdgeS003G020082F04AtanP1 q11EdgeS003G020082F04AtanP2 q11EdgeS003G020082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6322982611d064f9 : q11EdgeS003G020082F04AtanP3 = N3.frac (14703823910785198973704433350618433229496443591445476465087890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G020082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F04AtanP3_exact : (q11EdgeS003G020082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G020082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G020082F04AtanP3 = N3.frac (14703823910785198973704433350618433229496443591445476465087890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6322982611d064f9
  have hBridge2 : q11EdgeS003G020082F04AtanP2 = N3.frac (6001873836944730437440086780976279062890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6900a6cf77a489d7
  have hBridge3 : q11EdgeS003G020082F04AtanDown = N3.frac (49496183775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49496183775 : Int) * (49496183775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2449872208288573250625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F04AtanDown ^ 2) = (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) := pow_two q11EdgeS003G020082F04AtanDown
  have hBridge10 : (q11EdgeS003G020082F04AtanDown ^ 2) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6001873836944730437440086780976279062890625 : Int) * (2449872208288573250625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (14703823910785198973704433350618433229496443591445476465087890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F04AtanP2 * (q11EdgeS003G020082F04AtanDown ^ 2)) = N3.frac (14703823910785198973704433350618433229496443591445476465087890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14703823910785198973704433350618433229496443591445476465087890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (14703823910785198973704433350618433229496443591445476465087890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F04AtanP2 * (q11EdgeS003G020082F04AtanDown ^ 2)) = q11EdgeS003G020082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F04AtanDown ^ 2) 2 q11EdgeS003G020082F04AtanP2 q11EdgeS003G020082F04AtanP3 q11EdgeS003G020082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0ad732929fe0fc8c : q11EdgeS003G020082F04AtanP4 = N3.frac (36022489554601660685981498936047721411408644620602284698197276105513596923980712890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G020082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F04AtanP4_exact : (q11EdgeS003G020082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G020082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G020082F04AtanP4 = N3.frac (36022489554601660685981498936047721411408644620602284698197276105513596923980712890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ad732929fe0fc8c
  have hBridge2 : q11EdgeS003G020082F04AtanP3 = N3.frac (14703823910785198973704433350618433229496443591445476465087890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6322982611d064f9
  have hBridge3 : q11EdgeS003G020082F04AtanDown = N3.frac (49496183775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49496183775 : Int) * (49496183775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2449872208288573250625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F04AtanDown ^ 2) = (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) := pow_two q11EdgeS003G020082F04AtanDown
  have hBridge10 : (q11EdgeS003G020082F04AtanDown ^ 2) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14703823910785198973704433350618433229496443591445476465087890625 : Int) * (2449872208288573250625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (36022489554601660685981498936047721411408644620602284698197276105513596923980712890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F04AtanP3 * (q11EdgeS003G020082F04AtanDown ^ 2)) = N3.frac (36022489554601660685981498936047721411408644620602284698197276105513596923980712890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36022489554601660685981498936047721411408644620602284698197276105513596923980712890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (36022489554601660685981498936047721411408644620602284698197276105513596923980712890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F04AtanP3 * (q11EdgeS003G020082F04AtanDown ^ 2)) = q11EdgeS003G020082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F04AtanDown ^ 2) 3 q11EdgeS003G020082F04AtanP3 q11EdgeS003G020082F04AtanP4 q11EdgeS003G020082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_922e80cf1086bae5 : q11EdgeS003G020082F04AtanP5 = N3.frac (88250496033184033931608799096781830564121842544776847041809795572860721713463336388258646583652496337890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G020082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F04AtanP5_exact : (q11EdgeS003G020082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G020082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G020082F04AtanP5 = N3.frac (88250496033184033931608799096781830564121842544776847041809795572860721713463336388258646583652496337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_922e80cf1086bae5
  have hBridge2 : q11EdgeS003G020082F04AtanP4 = N3.frac (36022489554601660685981498936047721411408644620602284698197276105513596923980712890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ad732929fe0fc8c
  have hBridge3 : q11EdgeS003G020082F04AtanDown = N3.frac (49496183775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49496183775 : Int) * (49496183775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2449872208288573250625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F04AtanDown ^ 2) = (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) := pow_two q11EdgeS003G020082F04AtanDown
  have hBridge10 : (q11EdgeS003G020082F04AtanDown ^ 2) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36022489554601660685981498936047721411408644620602284698197276105513596923980712890625 : Int) * (2449872208288573250625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (88250496033184033931608799096781830564121842544776847041809795572860721713463336388258646583652496337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F04AtanP4 * (q11EdgeS003G020082F04AtanDown ^ 2)) = N3.frac (88250496033184033931608799096781830564121842544776847041809795572860721713463336388258646583652496337890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88250496033184033931608799096781830564121842544776847041809795572860721713463336388258646583652496337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (88250496033184033931608799096781830564121842544776847041809795572860721713463336388258646583652496337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F04AtanP4 * (q11EdgeS003G020082F04AtanDown ^ 2)) = q11EdgeS003G020082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F04AtanDown ^ 2) 4 q11EdgeS003G020082F04AtanP4 q11EdgeS003G020082F04AtanP5 q11EdgeS003G020082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_82ad3e2d5db1b11a : q11EdgeS003G020082F04AtanP6 = N3.frac (216202437599378542987941954175955959029617960798527410731307509062206389172063119739787590589302042635927671384871006011962890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G020082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F04AtanP6_exact : (q11EdgeS003G020082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G020082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G020082F04AtanP6 = N3.frac (216202437599378542987941954175955959029617960798527410731307509062206389172063119739787590589302042635927671384871006011962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_82ad3e2d5db1b11a
  have hBridge2 : q11EdgeS003G020082F04AtanP5 = N3.frac (88250496033184033931608799096781830564121842544776847041809795572860721713463336388258646583652496337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_922e80cf1086bae5
  have hBridge3 : q11EdgeS003G020082F04AtanDown = N3.frac (49496183775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49496183775 : Int) * (49496183775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2449872208288573250625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F04AtanDown ^ 2) = (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanDown) := pow_two q11EdgeS003G020082F04AtanDown
  have hBridge10 : (q11EdgeS003G020082F04AtanDown ^ 2) = N3.frac (2449872208288573250625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88250496033184033931608799096781830564121842544776847041809795572860721713463336388258646583652496337890625 : Int) * (2449872208288573250625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (216202437599378542987941954175955959029617960798527410731307509062206389172063119739787590589302042635927671384871006011962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F04AtanP5 * (q11EdgeS003G020082F04AtanDown ^ 2)) = N3.frac (216202437599378542987941954175955959029617960798527410731307509062206389172063119739787590589302042635927671384871006011962890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (216202437599378542987941954175955959029617960798527410731307509062206389172063119739787590589302042635927671384871006011962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (216202437599378542987941954175955959029617960798527410731307509062206389172063119739787590589302042635927671384871006011962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F04AtanP5 * (q11EdgeS003G020082F04AtanDown ^ 2)) = q11EdgeS003G020082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F04AtanDown ^ 2) 5 q11EdgeS003G020082F04AtanP5 q11EdgeS003G020082F04AtanP6 q11EdgeS003G020082F04AtanP5_exact hBridge19
def q11EdgeS003G020082F04AtanSeries : QI := ⟨((154564803103446204671818402416402689742310411421091059484480496877384234882283366114960112861793073655002319841678259858689753422545527831707441966886644572525 : Rat) / (1001 * 2 ^ 520)), ((154564803106571076618668830579374437755861907123710110728484686380991655522350719870907281445232865727383816848782632115519543284965017763898152300182830882451 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS003G020082F04AtanShifted : QI := ⟨((154564803103446204671818402416402689742310411421091059484480496877384234882283366114960112861793073655002319841678259858689753422545527831707441966886644572525 : Rat) / (1001 * 2 ^ 520)), ((154564803106571076618668830579374437755861907123710110728484686380991655522350719870907281445232865727383816848782632115519543284965017763898152300182830882451 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS003G020082F04AtanPositive : QI := ⟨((499956729004809574213225593870489397737118580293544945697478361177626795349455928392762900960960582811551972785059673771422970348942257811992593541790123085428223995485406173 : Rat) / (95462799072265625 * 2 ^ 520)), ((499956729005107585226640890835845137218595717139354904896451153931057738116320418764711046865491339413154355684139918053254756874828475957308584763052623582394296698446232611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G020082F04AtanValue : QI := ⟨((1677646036263 : Rat) / 1099511627776), ((1677646036265 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e0ff4fe69ea8411e : q11EdgeS003G020082F04AtanSeries.lo = N3.frac (154564803103446204671818402416402689742310411421091059484480496877384234882283366114960112861793073655002319841678259858689753422545527831707441966886644572525) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_632deddef519ede5 : q11EdgeS003G020082F04AtanSeries.hi = N3.frac (154564803106571076618668830579374437755861907123710110728484686380991655522350719870907281445232865727383816848782632115519543284965017763898152300182830882451) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F04AtanSeries_exact : atser q11EdgeS003G020082F04AtanRatio = q11EdgeS003G020082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G020082F04AtanRatio q11EdgeS003G020082F04AtanDown q11EdgeS003G020082F04AtanUp q11EdgeS003G020082F04AtanH0 q11EdgeS003G020082F04AtanP6 q11EdgeS003G020082F04AtanSeries
    q11EdgeS003G020082F04AtanDown_exact q11EdgeS003G020082F04AtanUp_exact q11EdgeS003G020082F04AtanH0_exact q11EdgeS003G020082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F04AtanDown = N3.frac (49496183775) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G020082F04AtanUp = N3.frac (1546755743) (34359738368) := rfl
  have hBridge6 : q11EdgeS003G020082F04AtanH0 = N3.frac (198699092705567255932517070619850134712255572078458721728484232262790691741015233653482669857675695254561377416502829515577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1b45f34eb262b4b8
  have hBridge7 : q11EdgeS003G020082F04AtanP6 = N3.frac (216202437599378542987941954175955959029617960798527410731307509062206389172063119739787590589302042635927671384871006011962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_82ad3e2d5db1b11a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (49496183775 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49496183775 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G020082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (49496183775 : Int) * (198699092705567255932517070619850134712255572078458721728484232262790691741015233653482669857675695254561377416502829515577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (9834846808480518865258323925724755430676308540363151609424641212268872172772664709987342896053169306670665343624358767510493417163175 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanH0) = N3.frac (9834846808480518865258323925724755430676308540363151609424641212268872172772664709987342896053169306670665343624358767510493417163175) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (49496183775 : Int) * (216202437599378542987941954175955959029617960798527410731307509062206389172063119739787590589302042635927671384871006011962890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10701195584021810189522912572925744834436341255724658470931703614580445345439606270540356763272554451290761440473384068237245082855224609375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanP6) = N3.frac (10701195584021810189522912572925744834436341255724658470931703614580445345439606270540356763272554451290761440473384068237245082855224609375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10701195584021810189522912572925744834436341255724658470931703614580445345439606270540356763272554451290761440473384068237245082855224609375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (10701195584021810189522912572925744834436341255724658470931703614580445345439606270540356763272554451290761440473384068237245082855224609375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanP6) / (13 : Rat)) = N3.frac (10701195584021810189522912572925744834436341255724658470931703614580445345439606270540356763272554451290761440473384068237245082855224609375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((9834846808480518865258323925724755430676308540363151609424641212268872172772664709987342896053169306670665343624358767510493417163175 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (10701195584021810189522912572925744834436341255724658470931703614580445345439606270540356763272554451290761440473384068237245082855224609375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (154564803103446204671818402416402689742310411421091059484480496877384234882283366114960112861793073655002319841678259858689753422545527831707441966886644572525 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanH0) - ((q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanP6) / (13 : Rat))) = N3.frac (154564803103446204671818402416402689742310411421091059484480496877384234882283366114960112861793073655002319841678259858689753422545527831707441966886644572525) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((9834846808480518865258323925724755430676308540363151609424641212268872172772664709987342896053169306670665343624358767510493417163175 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (10701195584021810189522912572925744834436341255724658470931703614580445345439606270540356763272554451290761440473384068237245082855224609375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (154564803103446206319802522355761458928838947651655763987677050258981639405765722760348696059492439318217261385651645357467015255446674340243184726591234416275 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanH0) + ((q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanP6) / (13 : Rat))) = N3.frac (154564803103446206319802522355761458928838947651655763987677050258981639405765722760348696059492439318217261385651645357467015255446674340243184726591234416275) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1546755743 : Int) * 1099511627776 - (49496183775 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G020082F04AtanUp - q11EdgeS003G020082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((154564803103446206319802522355761458928838947651655763987677050258981639405765722760348696059492439318217261385651645357467015255446674340243184726591234416275 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (154564803106571076618668830579374437755861907123710110728484686380991655522350719870907281445232865727383816848782632115519543284965017763898152300182830882451 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanH0) + ((q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G020082F04AtanUp - q11EdgeS003G020082F04AtanDown)) = N3.frac (154564803106571076618668830579374437755861907123710110728484686380991655522350719870907281445232865727383816848782632115519543284965017763898152300182830882451) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G020082F04AtanSeries.lo = N3.frac (154564803103446204671818402416402689742310411421091059484480496877384234882283366114960112861793073655002319841678259858689753422545527831707441966886644572525) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0ff4fe69ea8411e
  have hBridge52 : q11EdgeS003G020082F04AtanSeries.hi = N3.frac (154564803106571076618668830579374437755861907123710110728484686380991655522350719870907281445232865727383816848782632115519543284965017763898152300182830882451) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_632deddef519ede5
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (154564803103446204671818402416402689742310411421091059484480496877384234882283366114960112861793073655002319841678259858689753422545527831707441966886644572525 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (154564803103446204671818402416402689742310411421091059484480496877384234882283366114960112861793073655002319841678259858689753422545527831707441966886644572525 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanH0) - ((q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanP6) / (13 : Rat))) = q11EdgeS003G020082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (154564803106571076618668830579374437755861907123710110728484686380991655522350719870907281445232865727383816848782632115519543284965017763898152300182830882451 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (154564803106571076618668830579374437755861907123710110728484686380991655522350719870907281445232865727383816848782632115519543284965017763898152300182830882451 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanH0) + ((q11EdgeS003G020082F04AtanDown * q11EdgeS003G020082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G020082F04AtanUp - q11EdgeS003G020082F04AtanDown)) = q11EdgeS003G020082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a812df9a2d4d2e37 : q11EdgeS003G020082F04AtanShifted.lo = N3.frac (154564803103446204671818402416402689742310411421091059484480496877384234882283366114960112861793073655002319841678259858689753422545527831707441966886644572525) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bcacedbad4d06713 : q11EdgeS003G020082F04AtanShifted.hi = N3.frac (154564803106571076618668830579374437755861907123710110728484686380991655522350719870907281445232865727383816848782632115519543284965017763898152300182830882451) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F04AtanShifted_exact : atanS q11EdgeS003G020082F04AtanReduced = q11EdgeS003G020082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G020082F04AtanReduced q11EdgeS003G020082F04AtanRatio q11EdgeS003G020082F04AtanIndex q11EdgeS003G020082F04AtanSeries q11EdgeS003G020082F04AtanShifted
    q11EdgeS003G020082F04AtanIndex_exact q11EdgeS003G020082F04AtanRatio_exact q11EdgeS003G020082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F04AtanSeries.lo = N3.frac (154564803103446204671818402416402689742310411421091059484480496877384234882283366114960112861793073655002319841678259858689753422545527831707441966886644572525) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0ff4fe69ea8411e
  have hBridge5 : q11EdgeS003G020082F04AtanSeries.hi = N3.frac (154564803106571076618668830579374437755861907123710110728484686380991655522350719870907281445232865727383816848782632115519543284965017763898152300182830882451) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_632deddef519ede5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (154564803103446204671818402416402689742310411421091059484480496877384234882283366114960112861793073655002319841678259858689753422545527831707441966886644572525 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (154564803103446204671818402416402689742310411421091059484480496877384234882283366114960112861793073655002319841678259858689753422545527831707441966886644572525 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G020082F04AtanSeries.lo) = N3.frac (154564803103446204671818402416402689742310411421091059484480496877384234882283366114960112861793073655002319841678259858689753422545527831707441966886644572525) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (154564803106571076618668830579374437755861907123710110728484686380991655522350719870907281445232865727383816848782632115519543284965017763898152300182830882451 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (154564803106571076618668830579374437755861907123710110728484686380991655522350719870907281445232865727383816848782632115519543284965017763898152300182830882451 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G020082F04AtanSeries.hi) = N3.frac (154564803106571076618668830579374437755861907123710110728484686380991655522350719870907281445232865727383816848782632115519543284965017763898152300182830882451) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G020082F04AtanShifted.lo = N3.frac (154564803103446204671818402416402689742310411421091059484480496877384234882283366114960112861793073655002319841678259858689753422545527831707441966886644572525) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a812df9a2d4d2e37
  have hBridge17 : q11EdgeS003G020082F04AtanShifted.hi = N3.frac (154564803106571076618668830579374437755861907123710110728484686380991655522350719870907281445232865727383816848782632115519543284965017763898152300182830882451) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcacedbad4d06713
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (154564803103446204671818402416402689742310411421091059484480496877384234882283366114960112861793073655002319841678259858689753422545527831707441966886644572525 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (154564803103446204671818402416402689742310411421091059484480496877384234882283366114960112861793073655002319841678259858689753422545527831707441966886644572525 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G020082F04AtanSeries.lo) = q11EdgeS003G020082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (154564803106571076618668830579374437755861907123710110728484686380991655522350719870907281445232865727383816848782632115519543284965017763898152300182830882451 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (154564803106571076618668830579374437755861907123710110728484686380991655522350719870907281445232865727383816848782632115519543284965017763898152300182830882451 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G020082F04AtanSeries.hi) = q11EdgeS003G020082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G020082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0857af1ae5c5e73c : q11EdgeS003G020082F04AtanPositive.lo = N3.frac (499956729004809574213225593870489397737118580293544945697478361177626795349455928392762900960960582811551972785059673771422970348942257811992593541790123085428223995485406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bce0a991ebe4e880 : q11EdgeS003G020082F04AtanPositive.hi = N3.frac (499956729005107585226640890835845137218595717139354904896451153931057738116320418764711046865491339413154355684139918053254756874828475957308584763052623582394296698446232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F04AtanPositive_exact : atanP q11EdgeS003G020082F04AtanMagnitude = q11EdgeS003G020082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G020082F04AtanMagnitude q11EdgeS003G020082F04AtanReduced q11EdgeS003G020082F04AtanShifted q11EdgeS003G020082F04AtanPositive
    q11EdgeS003G020082F04AtanReduced_exact q11EdgeS003G020082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F04AtanMagnitude = N3.frac (8735616986642106569269) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (1 : Int) * 393247049725000000000 < (8735616986642106569269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8342369936917106569268 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G020082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G020082F04AtanShifted.lo = N3.frac (154564803103446204671818402416402689742310411421091059484480496877384234882283366114960112861793073655002319841678259858689753422545527831707441966886644572525) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a812df9a2d4d2e37
  have hBridge24 : q11EdgeS003G020082F04AtanShifted.hi = N3.frac (154564803106571076618668830579374437755861907123710110728484686380991655522350719870907281445232865727383816848782632115519543284965017763898152300182830882451) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcacedbad4d06713
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (154564803106571076618668830579374437755861907123710110728484686380991655522350719870907281445232865727383816848782632115519543284965017763898152300182830882451 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (499956729004809574213225593870489397737118580293544945697478361177626795349455928392762900960960582811551972785059673771422970348942257811992593541790123085428223995485406173 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082F04AtanShifted.hi) = N3.frac (499956729004809574213225593870489397737118580293544945697478361177626795349455928392762900960960582811551972785059673771422970348942257811992593541790123085428223995485406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (154564803103446204671818402416402689742310411421091059484480496877384234882283366114960112861793073655002319841678259858689753422545527831707441966886644572525 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (499956729005107585226640890835845137218595717139354904896451153931057738116320418764711046865491339413154355684139918053254756874828475957308584763052623582394296698446232611 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082F04AtanShifted.lo) = N3.frac (499956729005107585226640890835845137218595717139354904896451153931057738116320418764711046865491339413154355684139918053254756874828475957308584763052623582394296698446232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G020082F04AtanPositive.lo = N3.frac (499956729004809574213225593870489397737118580293544945697478361177626795349455928392762900960960582811551972785059673771422970348942257811992593541790123085428223995485406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0857af1ae5c5e73c
  have hBridge46 : q11EdgeS003G020082F04AtanPositive.hi = N3.frac (499956729005107585226640890835845137218595717139354904896451153931057738116320418764711046865491339413154355684139918053254756874828475957308584763052623582394296698446232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bce0a991ebe4e880
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (499956729004809574213225593870489397737118580293544945697478361177626795349455928392762900960960582811551972785059673771422970348942257811992593541790123085428223995485406173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (499956729004809574213225593870489397737118580293544945697478361177626795349455928392762900960960582811551972785059673771422970348942257811992593541790123085428223995485406173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082F04AtanShifted.hi) = q11EdgeS003G020082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (499956729005107585226640890835845137218595717139354904896451153931057738116320418764711046865491339413154355684139918053254756874828475957308584763052623582394296698446232611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (499956729005107585226640890835845137218595717139354904896451153931057738116320418764711046865491339413154355684139918053254756874828475957308584763052623582394296698446232611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082F04AtanShifted.lo) = q11EdgeS003G020082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G020082F04AtanValue_exact : atanI q11EdgeS003G020082F04AtanArgument = q11EdgeS003G020082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G020082F04AtanArgument q11EdgeS003G020082F04AtanMagnitude q11EdgeS003G020082F04AtanPositive q11EdgeS003G020082F04AtanValue
    q11EdgeS003G020082F04AtanMagnitude_exact q11EdgeS003G020082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F04AtanArgument = N3.frac (8735616986642106569269) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (0 : Int) * 393247049725000000000 ≤ (8735616986642106569269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8735616986642106569269 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G020082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082F04AtanPositive.lo = N3.frac (499956729004809574213225593870489397737118580293544945697478361177626795349455928392762900960960582811551972785059673771422970348942257811992593541790123085428223995485406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0857af1ae5c5e73c
  have hBridge10 : q11EdgeS003G020082F04AtanPositive.hi = N3.frac (499956729005107585226640890835845137218595717139354904896451153931057738116320418764711046865491339413154355684139918053254756874828475957308584763052623582394296698446232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bce0a991ebe4e880
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1677646036263 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (499956729004809574213225593870489397737118580293544945697478361177626795349455928392762900960960582811551972785059673771422970348942257811992593541790123085428223995485406173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 45494252519325755371614259464382401803555002789816972433785863965742199926399397284707955157085080193920294168184207061860200894210130354828959177439082488901416527748661248 rfl
  have hInt13 : (499956729004809574213225593870489397737118580293544945697478361177626795349455928392762900960960582811551972785059673771422970348942257811992593541790123085428223995485406173 : Int) * 1099511627776 < ((1677646036263 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 282172147331078045816706029188060273333330866019093812993491601980680793093708525659107381084737925936883462912984556046162446486032997489809226434257455111098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G020082F04AtanPositive.lo) = N3.frac (1677646036263) 1099511627776 := root129_rdn_cert (1677646036263 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1677646036265 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (499956729005107585226640890835845137218595717139354904896451153931057738116320418764711046865491339413154355684139918053254756874828475957308584763052623582394296698446232611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 45494427124350493660016166995056660931083697995626614468061288420788291379677066096652703399956025351261860647599150049137227434980220083448876772918091967319828135344603135 rfl
  have hInt17 : (499956729005107585226640890835845137218595717139354904896451153931057738116320418764711046865491339413154355684139918053254756874828475957308584763052623582394296698446232611 : Int) * 1099511627776 ≤ (1677646036265 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 282171972726053307528304121657386014205802170813284170959216177525634701640430856847162632841866980779541896433569613058885419945262907761189308838778445632680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G020082F04AtanPositive.hi) = N3.frac (1677646036265) 1099511627776 := root129_rup_cert (1677646036265 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G020082F04AtanValue.lo = N3.frac (1677646036263) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G020082F04AtanValue.hi = N3.frac (1677646036265) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1677646036263 : Int) * 1099511627776 = (1677646036263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G020082F04AtanPositive.lo) = q11EdgeS003G020082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1677646036265 : Int) * 1099511627776 = (1677646036265 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G020082F04AtanPositive.hi) = q11EdgeS003G020082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G020082F04 : EV := ⟨⟨((7505902039903 : Rat) / 1099511627776), ((7505902040261 : Rat) / 1099511627776)⟩, ⟨((529574324477 : Rat) / 274877906944), ((264787162245 : Rat) / 137438953472)⟩, ⟨((1677646036263 : Rat) / 1099511627776), ((1677646036265 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G020082F04AtU_exact : edge q11EdgeS003G020082F04U q11EdgeS003G020082Y = q11EdgeS003G020082F04 := by
  refine q11Edge082_exact q11EdgeS003G020082F04U q11EdgeS003G020082Y q11EdgeS003G020082F04LogArgument q11EdgeS003G020082F04AtanArgument q11EdgeS003G020082F04LogValue q11EdgeS003G020082F04AtanValue q11EdgeS003G020082F04
    q11EdgeS003G020082F04LogArgument_exact q11EdgeS003G020082F04AtanArgument_exact q11EdgeS003G020082F04LogValue_exact q11EdgeS003G020082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F04U = N3.frac (8735616986642106569269) (1273591196524462405000) := rfl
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
  have hInt18 : (0 : Int) * 1273591196524462405000 ≤ (8735616986642106569269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8735616986642106569269 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G020082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254718239304892481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254718239304892480 rfl
  have hInt22 : (0 : Int) * 254718239304892481 ≤ (78649409945000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78649409945000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G020082F04LogValue.lo = N3.frac (529574324477) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G020082F04LogValue.hi = N3.frac (264787162245) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (529574324477 : Int) * (274877906944 : Int) = (529574324477 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F04LogValue.lo) = N3.frac (529574324477) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (264787162245 : Int) * (137438953472 : Int) = (264787162245 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F04LogValue.hi) = N3.frac (264787162245) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G020082F04AtanValue.lo = N3.frac (1677646036263) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G020082F04AtanValue.hi = N3.frac (1677646036265) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((529574324477 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (254696417533 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F04LogValue.lo) - (1 : Rat)) = N3.frac (254696417533) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (350082082402948793181216440320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8735616986642106569269 : Int) * (254696417533 : Int) * (350082082402948793181216440320000 : Int) = (2224930351438165258405219410593377 : Int) * 1273591196524462405000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F04LogValue.lo) - (1 : Rat))) = N3.frac (2224930351438165258405219410593377) (350082082402948793181216440320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (78649409945000000 : Int) * (1677646036263 : Int) * (4376026030036859914765205504 : Int) = (2061654232010203481805234375 : Int) * 254718239304892481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G020082Y * q11EdgeS003G020082F04AtanValue.lo) = N3.frac (2061654232010203481805234375) (4376026030036859914765205504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (350082082402948793181216440320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (350082082402948793181216440320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2224930351438165258405219410593377 : Int) * 4376026030036859914765205504 + (2061654232010203481805234375 : Int) * 350082082402948793181216440320000) * (350082082402948793181216440320000 : Int) = (2389862689998981536949638160593377 : Int) * 350082082402948793181216440320000 * 4376026030036859914765205504 := rfl
  have hBridge57 : ((q11EdgeS003G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F04AtanValue.lo)) = N3.frac (2389862689998981536949638160593377) (350082082402948793181216440320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((264787162245 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (127348208773 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F04LogValue.hi) - (1 : Rat)) = N3.frac (127348208773) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (175041041201474396590608220160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8735616986642106569269 : Int) * (127348208773 : Int) * (175041041201474396590608220160000 : Int) = (1112465175775864139615783397996937 : Int) * 1273591196524462405000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS003G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F04LogValue.hi) - (1 : Rat))) = N3.frac (1112465175775864139615783397996937) (175041041201474396590608220160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (78649409945000000 : Int) * (1677646036265 : Int) * (4376026030036859914765205504 : Int) = (2061654232012661275866015625 : Int) * 254718239304892481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G020082Y * q11EdgeS003G020082F04AtanValue.hi) = N3.frac (2061654232012661275866015625) (4376026030036859914765205504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (175041041201474396590608220160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (175041041201474396590608220160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1112465175775864139615783397996937 : Int) * 4376026030036859914765205504 + (2061654232012661275866015625 : Int) * 175041041201474396590608220160000) * (175041041201474396590608220160000 : Int) = (1194931345056370590650424022996937 : Int) * 175041041201474396590608220160000 * 4376026030036859914765205504 := rfl
  have hBridge77 : ((q11EdgeS003G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F04AtanValue.hi)) = N3.frac (1194931345056370590650424022996937) (175041041201474396590608220160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (350082082402948793181216440320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7505902039903 : Int) * 350082082402948793181216440320000 ≤ (2389862689998981536949638160593377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126778712322407547382185225879552 rfl
  have hInt80 : (2389862689998981536949638160593377 : Int) * 1099511627776 < ((7505902039903 : Int)+1) * 350082082402948793181216440320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223303370080541245799031214440447 rfl
  have hBridge81 : (rdn ((q11EdgeS003G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F04AtanValue.lo))) = N3.frac (7505902039903) 1099511627776 := root129_rdn_cert (7505902039903 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (175041041201474396590608220160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7505902040261 : Int)-1) * 175041041201474396590608220160000 < (1194931345056370590650424022996937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113763515143656456705395090522111 rfl
  have hInt84 : (1194931345056370590650424022996937 : Int) * 1099511627776 ≤ (7505902040261 : Int) * 175041041201474396590608220160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61277526057817939885213129637888 rfl
  have hBridge85 : (rup ((q11EdgeS003G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F04AtanValue.hi))) = N3.frac (7505902040261) 1099511627776 := root129_rup_cert (7505902040261 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G020082F04.g.lo = N3.frac (7505902039903) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7505902039903 : Int) * 1099511627776 = (7505902039903 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F04AtanValue.lo))) = q11EdgeS003G020082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G020082F04.g.hi = N3.frac (7505902040261) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7505902040261 : Int) * 1099511627776 = (7505902040261 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F04AtanValue.hi))) = q11EdgeS003G020082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G020082F04.l.lo = N3.frac (529574324477) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (529574324477 : Int) * 274877906944 = (529574324477 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F04LogValue.lo) = q11EdgeS003G020082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G020082F04.l.hi = N3.frac (264787162245) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (264787162245 : Int) * 137438953472 = (264787162245 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F04LogValue.hi) = q11EdgeS003G020082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G020082F04.a.lo = N3.frac (1677646036263) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1677646036263 : Int) * 1099511627776 = (1677646036263 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G020082F04AtanValue.lo = q11EdgeS003G020082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G020082F04.a.hi = N3.frac (1677646036265) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1677646036265 : Int) * 1099511627776 = (1677646036265 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G020082F04AtanValue.hi = q11EdgeS003G020082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G020082F04_exact : edge (q11EdgeS003G020082X + frequencyEdge 4) q11EdgeS003G020082Y = q11EdgeS003G020082F04 := by
  rw [q11EdgeS003G020082F04U_exact]
  exact q11EdgeS003G020082F04AtU_exact

end Li2Lean.P0.Q11Data
end
