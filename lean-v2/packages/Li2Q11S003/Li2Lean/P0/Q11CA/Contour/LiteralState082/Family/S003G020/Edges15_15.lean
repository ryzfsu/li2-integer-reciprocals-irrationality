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
def q11EdgeS003G020082E2U : Rat := ((457274209233100936769 : Rat) / 1273591196524462405000)
def q11EdgeS003G020082E2LogArgument : Rat := ((363742944547174396586368028164585336159361 : Rat) / 1622034535864611819557033574258384025000000)
def q11EdgeS003G020082E2AtanArgument : Rat := ((457274209233100936769 : Rat) / 393247049725000000000)
theorem q11EdgeS003G020082E2U_exact : q11EdgeS003G020082X - 2 = q11EdgeS003G020082E2U := by
  have hBridge1 : q11EdgeS003G020082X = N3.frac (3004456602282025746769) (1273591196524462405000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004456602282025746769 : Int) * 1 - (2 : Int) * 1273591196524462405000) * (1273591196524462405000 : Int) = (457274209233100936769 : Int) * 1273591196524462405000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G020082X - (2 : Rat)) = N3.frac (457274209233100936769) (1273591196524462405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G020082E2U = N3.frac (457274209233100936769) (1273591196524462405000) := rfl
  have hInt9 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (457274209233100936769 : Int) * 1273591196524462405000 = (457274209233100936769 : Int) * 1273591196524462405000 := rfl
  have hBridge12 : (q11EdgeS003G020082X - (2 : Rat)) = q11EdgeS003G020082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G020082E2LogArgument_exact : q11EdgeS003G020082E2U ^ 2 + q11EdgeS003G020082Y ^ 2 = q11EdgeS003G020082E2LogArgument := by
  have hBridge1 : q11EdgeS003G020082E2U = N3.frac (457274209233100936769) (1273591196524462405000) := rfl
  have hInt2 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (457274209233100936769 : Int) * (457274209233100936769 : Int) * (1622034535864611819557033574258384025000000 : Int) = (209099702429757774010743028164585336159361 : Int) * 1273591196524462405000 * 1273591196524462405000 := rfl
  have hBridge6 : (q11EdgeS003G020082E2U * q11EdgeS003G020082E2U) = N3.frac (209099702429757774010743028164585336159361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E2U ^ 2) = (q11EdgeS003G020082E2U * q11EdgeS003G020082E2U) := pow_two q11EdgeS003G020082E2U
  have hBridge8 : (q11EdgeS003G020082E2U ^ 2) = N3.frac (209099702429757774010743028164585336159361) (1622034535864611819557033574258384025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((209099702429757774010743028164585336159361 : Int) * 64881381434584472782281342970335361 + (6185729684696664903025000000000000 : Int) * 1622034535864611819557033574258384025000000) * (1622034535864611819557033574258384025000000 : Int) = (363742944547174396586368028164585336159361 : Int) * 1622034535864611819557033574258384025000000 * 64881381434584472782281342970335361 := rfl
  have hBridge21 : ((q11EdgeS003G020082E2U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = N3.frac (363742944547174396586368028164585336159361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G020082E2LogArgument = N3.frac (363742944547174396586368028164585336159361) (1622034535864611819557033574258384025000000) := rfl
  have hInt23 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (363742944547174396586368028164585336159361 : Int) * 1622034535864611819557033574258384025000000 = (363742944547174396586368028164585336159361 : Int) * 1622034535864611819557033574258384025000000 := rfl
  have hBridge26 : ((q11EdgeS003G020082E2U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = q11EdgeS003G020082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G020082E2AtanArgument_exact : q11EdgeS003G020082E2U / q11EdgeS003G020082Y = q11EdgeS003G020082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G020082E2U = N3.frac (457274209233100936769) (1273591196524462405000) := rfl
  have hBridge2 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78649409945000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (457274209233100936769 : Int) * 254718239304892481 * (393247049725000000000 : Int) = (457274209233100936769 : Int) * 1273591196524462405000 * (78649409945000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G020082E2U / q11EdgeS003G020082Y) = N3.frac (457274209233100936769) (393247049725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G020082E2AtanArgument = N3.frac (457274209233100936769) (393247049725000000000) := rfl
  have hInt10 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (457274209233100936769 : Int) * 393247049725000000000 = (457274209233100936769 : Int) * 393247049725000000000 := rfl
  have hBridge13 : (q11EdgeS003G020082E2U / q11EdgeS003G020082Y) = q11EdgeS003G020082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G020082E2LogK : Int := -2
def q11EdgeS003G020082E2LogDown : Rat := ((986266539233 : Rat) / 1099511627776)
def q11EdgeS003G020082E2LogUp : Rat := ((493133269617 : Rat) / 549755813888)
def q11EdgeS003G020082E2LogY : Rat := ((-113245088543 : Rat) / 2085778167009)
theorem q11EdgeS003G020082E2LogK_exact : logRed q11EdgeS003G020082E2LogArgument = q11EdgeS003G020082E2LogK := by
  have hBridge1 : q11EdgeS003G020082E2LogArgument = N3.frac (363742944547174396586368028164585336159361) (1622034535864611819557033574258384025000000) := rfl
  have hInt2 : (1622034535864611819557033574258384025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-374500791708000669832373024690779420845759 : Int) * 363742944547174396586368028164585336159361 + (83982195014426248502116512549172015569097 : Int) * 1622034535864611819557033574258384025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G020082E2LogArgument.num = (363742944547174396586368028164585336159361 : Int) ∧ q11EdgeS003G020082E2LogArgument.den = (1622034535864611819557033574258384025000000 : Nat) := N3.canonical hInt2 (-374500791708000669832373024690779420845759) (83982195014426248502116512549172015569097) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 363742944547174396586368028164585336159361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (363742944547174396586368028164585336159361 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 363742944547174396586368028164585336159361 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1622034535864611819557033574258384025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1622034535864611819557033574258384025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1622034535864611819557033574258384025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (405508633966152954889258393564596006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (363742944547174396586368028164585336159361 : Int) * 4 * (405508633966152954889258393564596006250000 : Int) = (363742944547174396586368028164585336159361 : Int) * 1622034535864611819557033574258384025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G020082E2LogArgument / pow2z (-2 : Int)) = N3.frac (363742944547174396586368028164585336159361) (405508633966152954889258393564596006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (405508633966152954889258393564596006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405508633966152954889258393564596006249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (363742944547174396586368028164585336159361 : Int) * 3 ≤ (4 : Int) * 405508633966152954889258393564596006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 530805702223088629797929489764628016521917 rfl
  have hBridge43 : (q11EdgeS003G020082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (405508633966152954889258393564596006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405508633966152954889258393564596006249999 rfl
  have hInt46 : (2 : Int) * 405508633966152954889258393564596006250000 ≤ (363742944547174396586368028164585336159361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280211565709217279980587297364563995978083 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G020082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (138 : Int) - 140 = -2 := rfl
  have he : (Nat.log2 q11EdgeS003G020082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G020082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 363742944547174396586368028164585336159361 : Int) - (Nat.log2 1622034535864611819557033574258384025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS003G020082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS003G020082E2LogDown_exact : rdn (q11EdgeS003G020082E2LogArgument / pow2z q11EdgeS003G020082E2LogK) = q11EdgeS003G020082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G020082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G020082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G020082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G020082E2LogArgument = N3.frac (363742944547174396586368028164585336159361) (1622034535864611819557033574258384025000000) := rfl
  have hInt11 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (405508633966152954889258393564596006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (363742944547174396586368028164585336159361 : Int) * 4 * (405508633966152954889258393564596006250000 : Int) = (363742944547174396586368028164585336159361 : Int) * 1622034535864611819557033574258384025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G020082E2LogArgument / pow2z q11EdgeS003G020082E2LogK) = N3.frac (363742944547174396586368028164585336159361) (405508633966152954889258393564596006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (405508633966152954889258393564596006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (986266539233 : Int) * 405508633966152954889258393564596006250000 ≤ (363742944547174396586368028164585336159361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199994334662445832195454878678427043761136 rfl
  have hInt19 : (363742944547174396586368028164585336159361 : Int) * 1099511627776 < ((986266539233 : Int)+1) * 405508633966152954889258393564596006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205514299303707122693803514886168962488863 rfl
  have hBridge20 : (rdn (q11EdgeS003G020082E2LogArgument / pow2z q11EdgeS003G020082E2LogK)) = N3.frac (986266539233) 1099511627776 := root129_rdn_cert (986266539233 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G020082E2LogDown = N3.frac (986266539233) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (986266539233 : Int) * 1099511627776 = (986266539233 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G020082E2LogArgument / pow2z q11EdgeS003G020082E2LogK)) = q11EdgeS003G020082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G020082E2LogUp_exact : rup (q11EdgeS003G020082E2LogArgument / pow2z q11EdgeS003G020082E2LogK) = q11EdgeS003G020082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS003G020082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G020082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G020082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G020082E2LogArgument = N3.frac (363742944547174396586368028164585336159361) (1622034535864611819557033574258384025000000) := rfl
  have hInt18 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (405508633966152954889258393564596006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (363742944547174396586368028164585336159361 : Int) * 4 * (405508633966152954889258393564596006250000 : Int) = (363742944547174396586368028164585336159361 : Int) * 1622034535864611819557033574258384025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G020082E2LogArgument / pow2z q11EdgeS003G020082E2LogK) = N3.frac (363742944547174396586368028164585336159361) (405508633966152954889258393564596006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (405508633966152954889258393564596006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((986266539234 : Int)-1) * 405508633966152954889258393564596006250000 < (363742944547174396586368028164585336159361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199994334662445832195454878678427043761135 rfl
  have hInt26 : (363742944547174396586368028164585336159361 : Int) * 1099511627776 ≤ (986266539234 : Int) * 405508633966152954889258393564596006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205514299303707122693803514886168962488864 rfl
  have hBridge27 : (rup (q11EdgeS003G020082E2LogArgument / pow2z q11EdgeS003G020082E2LogK)) = N3.frac (986266539234) 1099511627776 := root129_rup_cert (986266539234 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G020082E2LogUp = N3.frac (493133269617) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (986266539234 : Int) * 549755813888 = (493133269617 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G020082E2LogArgument / pow2z q11EdgeS003G020082E2LogK)) = q11EdgeS003G020082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G020082E2LogY_exact : logCoordinate q11EdgeS003G020082E2LogDown = q11EdgeS003G020082E2LogY := by
  have hBridge1 : q11EdgeS003G020082E2LogDown = N3.frac (986266539233) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((986266539233 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-113245088543 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G020082E2LogDown - (1 : Rat)) = N3.frac (-113245088543) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((986266539233 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2085778167009 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G020082E2LogDown + (1 : Rat)) = N3.frac (2085778167009) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-113245088543 : Int) * 1099511627776 * (2085778167009 : Int) = (-113245088543 : Int) * 1099511627776 * (2085778167009 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G020082E2LogDown - (1 : Rat)) / (q11EdgeS003G020082E2LogDown + (1 : Rat))) = N3.frac (-113245088543) (2085778167009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G020082E2LogDown = ((q11EdgeS003G020082E2LogDown - (1 : Rat)) / (q11EdgeS003G020082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G020082E2LogDown = N3.frac (-113245088543) (2085778167009) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G020082E2LogY = N3.frac (-113245088543) (2085778167009) := rfl
  have hInt23 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-113245088543 : Int) * 2085778167009 = (-113245088543 : Int) * 2085778167009 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G020082E2LogDown = q11EdgeS003G020082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G020082E2LogH0 : Rat := ((200192560601214166482346181612323199113946089923781502693417017859142127687941415847647817923138891125046197629898321771179524 : Rat) / 199995694480170540608474000973793821546398317329790397405509859250824333496015802640688705082004251780523291079489570146514795)
def q11EdgeS003G020082E2LogH1 : Rat := ((15350843102760068307638054292254999806202069992077255812191722447363704082647056028483542099927740121 : Rat) / 45971048793752121492809169409586770345511538003834940993271877530953078930967259986271459489762609195)
def q11EdgeS003G020082E2LogH2 : Rat := ((2117842975083885922579667123690825146229311174048976949101328105451448333344 : Rat) / 10566914116279011090913518775074698654308508361463518330497573099915444111595)
def q11EdgeS003G020082E2LogH3 : Rat := ((69557007131998113044730493781270267141305806026045 : Rat) / 485782582171552225703641603764492558684528517116399)
def q11EdgeS003G020082E2LogH4 : Rat := ((1776688749348061853512316 : Rat) / 15951725393895220952022297)
def q11EdgeS003G020082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082E2LogP1 : Rat := ((12824450079111909862849 : Rat) / 4350470561971423896006081)
def q11EdgeS003G020082E2LogP2 : Rat := ((164466519831633471139921998247544881990396801 : Rat) / 18926594110579956845596426120694515273423188978561)
def q11EdgeS003G020082E2LogP3 : Rat := ((2109192673266052361337027330806471293910230697920314475134998346049 : Rat) / 82339590516459826682443003442140508994611753465949493484396673505834629441)
def q11EdgeS003G020082E2LogP4 : Rat := ((27049236145529085856154096286831089237754207047915551592672085017096274473537185431033601 : Rat) / 358215964626639907736175346048728080614375620809103436311209435306127887773770857035881502517630721)
def q11EdgeS003G020082E2LogP5 : Rat := ((346891578626447216911969556164527119692841797719649305671477075068665150070453753007018919497592930236220589249 : Rat) / 1558408008936393822923174033562029778283623251920444655107869033123306494774149111485886013626007156731350320099918728414401)
def q11EdgeS003G020082E2LogP6 : Rat := ((4448693732959196311403596918448521023479343080944025490560729878161104791567759482518600751891613103093064421264132071985965553910401 : Rat) / 6779808166418281027737586780447942557034317612081365381535073049958669448857142448489684466040868340450483185337333709271799260685171927713783972481)
theorem q11EdgeS003G020082E2LogH6_exact : hsum (q11EdgeS003G020082E2LogY ^ 2) 6 0 = q11EdgeS003G020082E2LogH6 := by
  have hBridge1 : q11EdgeS003G020082E2LogY = N3.frac (-113245088543) (2085778167009) := rfl
  have hInt2 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113245088543 : Int) * (-113245088543 : Int) * (4350470561971423896006081 : Int) = (12824450079111909862849 : Int) * 2085778167009 * 2085778167009 := rfl
  have hBridge6 : (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) = N3.frac (12824450079111909862849) (4350470561971423896006081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E2LogY ^ 2) = (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) := pow_two q11EdgeS003G020082E2LogY
  have hBridge8 : (q11EdgeS003G020082E2LogY ^ 2) = N3.frac (12824450079111909862849) (4350470561971423896006081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G020082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G020082E2LogH5_exact : hsum (q11EdgeS003G020082E2LogY ^ 2) 5 1 = q11EdgeS003G020082E2LogH5 := by
  have hBridge1 : q11EdgeS003G020082E2LogY = N3.frac (-113245088543) (2085778167009) := rfl
  have hInt2 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113245088543 : Int) * (-113245088543 : Int) * (4350470561971423896006081 : Int) = (12824450079111909862849 : Int) * 2085778167009 * 2085778167009 := rfl
  have hBridge6 : (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) = N3.frac (12824450079111909862849) (4350470561971423896006081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E2LogY ^ 2) = (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) := pow_two q11EdgeS003G020082E2LogY
  have hBridge8 : (q11EdgeS003G020082E2LogY ^ 2) = N3.frac (12824450079111909862849) (4350470561971423896006081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12824450079111909862849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4350470561971423896006081 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G020082E2LogY ^ 2) * q11EdgeS003G020082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082E2LogY ^ 2) * q11EdgeS003G020082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082E2LogY ^ 2) * q11EdgeS003G020082E2LogH6)) = q11EdgeS003G020082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082E2LogY ^ 2) 5 0 q11EdgeS003G020082E2LogH6 q11EdgeS003G020082E2LogH5 q11EdgeS003G020082E2LogH6_exact hBridge32
theorem q11EdgeS003G020082E2LogH4_exact : hsum (q11EdgeS003G020082E2LogY ^ 2) 4 2 = q11EdgeS003G020082E2LogH4 := by
  have hBridge1 : q11EdgeS003G020082E2LogY = N3.frac (-113245088543) (2085778167009) := rfl
  have hInt2 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113245088543 : Int) * (-113245088543 : Int) * (4350470561971423896006081 : Int) = (12824450079111909862849 : Int) * 2085778167009 * 2085778167009 := rfl
  have hBridge6 : (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) = N3.frac (12824450079111909862849) (4350470561971423896006081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E2LogY ^ 2) = (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) := pow_two q11EdgeS003G020082E2LogY
  have hBridge8 : (q11EdgeS003G020082E2LogY ^ 2) = N3.frac (12824450079111909862849) (4350470561971423896006081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082E2LogH4 = N3.frac (1776688749348061853512316) (15951725393895220952022297) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47855176181685662856066891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12824450079111909862849 : Int) * (1 : Int) * (47855176181685662856066891 : Int) = (12824450079111909862849 : Int) * 4350470561971423896006081 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G020082E2LogY ^ 2) * q11EdgeS003G020082E2LogH5) = N3.frac (12824450079111909862849) (47855176181685662856066891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47855176181685662856066891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15951725393895220952022297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47855176181685662856066891 + (12824450079111909862849 : Int) * 9) * (15951725393895220952022297 : Int) = (1776688749348061853512316 : Int) * 9 * 47855176181685662856066891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082E2LogY ^ 2) * q11EdgeS003G020082E2LogH5)) = N3.frac (1776688749348061853512316) (15951725393895220952022297) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15951725393895220952022297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15951725393895220952022297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1776688749348061853512316 : Int) * 15951725393895220952022297 = (1776688749348061853512316 : Int) * 15951725393895220952022297 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082E2LogY ^ 2) * q11EdgeS003G020082E2LogH5)) = q11EdgeS003G020082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082E2LogY ^ 2) 4 1 q11EdgeS003G020082E2LogH5 q11EdgeS003G020082E2LogH4 q11EdgeS003G020082E2LogH5_exact hBridge32
theorem q11EdgeS003G020082E2LogH3_exact : hsum (q11EdgeS003G020082E2LogY ^ 2) 3 3 = q11EdgeS003G020082E2LogH3 := by
  have hBridge1 : q11EdgeS003G020082E2LogY = N3.frac (-113245088543) (2085778167009) := rfl
  have hInt2 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113245088543 : Int) * (-113245088543 : Int) * (4350470561971423896006081 : Int) = (12824450079111909862849 : Int) * 2085778167009 * 2085778167009 := rfl
  have hBridge6 : (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) = N3.frac (12824450079111909862849) (4350470561971423896006081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E2LogY ^ 2) = (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) := pow_two q11EdgeS003G020082E2LogY
  have hBridge8 : (q11EdgeS003G020082E2LogY ^ 2) = N3.frac (12824450079111909862849) (4350470561971423896006081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082E2LogH3 = N3.frac (69557007131998113044730493781270267141305806026045) (485782582171552225703641603764492558684528517116399) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082E2LogH4 = N3.frac (1776688749348061853512316) (15951725393895220952022297) := rfl
  have hInt19 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15951725393895220952022297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69397511738793175100520229109213222669218359588057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12824450079111909862849 : Int) * (1776688749348061853512316 : Int) * (69397511738793175100520229109213222669218359588057 : Int) = (22785056172133992030037810293863496012492348284 : Int) * 4350470561971423896006081 * 15951725393895220952022297 := rfl
  have hBridge23 : ((q11EdgeS003G020082E2LogY ^ 2) * q11EdgeS003G020082E2LogH4) = N3.frac (22785056172133992030037810293863496012492348284) (69397511738793175100520229109213222669218359588057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69397511738793175100520229109213222669218359588057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (485782582171552225703641603764492558684528517116399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69397511738793175100520229109213222669218359588057 + (22785056172133992030037810293863496012492348284 : Int) * 7) * (485782582171552225703641603764492558684528517116399 : Int) = (69557007131998113044730493781270267141305806026045 : Int) * 7 * 69397511738793175100520229109213222669218359588057 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082E2LogY ^ 2) * q11EdgeS003G020082E2LogH4)) = N3.frac (69557007131998113044730493781270267141305806026045) (485782582171552225703641603764492558684528517116399) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (485782582171552225703641603764492558684528517116399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (485782582171552225703641603764492558684528517116399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69557007131998113044730493781270267141305806026045 : Int) * 485782582171552225703641603764492558684528517116399 = (69557007131998113044730493781270267141305806026045 : Int) * 485782582171552225703641603764492558684528517116399 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082E2LogY ^ 2) * q11EdgeS003G020082E2LogH4)) = q11EdgeS003G020082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082E2LogY ^ 2) 3 2 q11EdgeS003G020082E2LogH4 q11EdgeS003G020082E2LogH3 q11EdgeS003G020082E2LogH4_exact hBridge32
theorem q11EdgeS003G020082E2LogH2_exact : hsum (q11EdgeS003G020082E2LogY ^ 2) 2 4 = q11EdgeS003G020082E2LogH2 := by
  have hBridge1 : q11EdgeS003G020082E2LogY = N3.frac (-113245088543) (2085778167009) := rfl
  have hInt2 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113245088543 : Int) * (-113245088543 : Int) * (4350470561971423896006081 : Int) = (12824450079111909862849 : Int) * 2085778167009 * 2085778167009 := rfl
  have hBridge6 : (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) = N3.frac (12824450079111909862849) (4350470561971423896006081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E2LogY ^ 2) = (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) := pow_two q11EdgeS003G020082E2LogY
  have hBridge8 : (q11EdgeS003G020082E2LogY ^ 2) = N3.frac (12824450079111909862849) (4350470561971423896006081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082E2LogH2 = N3.frac (2117842975083885922579667123690825146229311174048976949101328105451448333344) (10566914116279011090913518775074698654308508361463518330497573099915444111595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082E2LogH3 = N3.frac (69557007131998113044730493781270267141305806026045) (485782582171552225703641603764492558684528517116399) := rfl
  have hInt19 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (485782582171552225703641603764492558684528517116399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2113382823255802218182703755014939730861701672292703666099514619983088822319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12824450079111909862849 : Int) * (69557007131998113044730493781270267141305806026045 : Int) * (2113382823255802218182703755014939730861701672292703666099514619983088822319 : Int) = (892030365616740879392673735177083073521900351254656600362697093671902205 : Int) * 4350470561971423896006081 * 485782582171552225703641603764492558684528517116399 := rfl
  have hBridge23 : ((q11EdgeS003G020082E2LogY ^ 2) * q11EdgeS003G020082E2LogH3) = N3.frac (892030365616740879392673735177083073521900351254656600362697093671902205) (2113382823255802218182703755014939730861701672292703666099514619983088822319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2113382823255802218182703755014939730861701672292703666099514619983088822319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10566914116279011090913518775074698654308508361463518330497573099915444111595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2113382823255802218182703755014939730861701672292703666099514619983088822319 + (892030365616740879392673735177083073521900351254656600362697093671902205 : Int) * 5) * (10566914116279011090913518775074698654308508361463518330497573099915444111595 : Int) = (2117842975083885922579667123690825146229311174048976949101328105451448333344 : Int) * 5 * 2113382823255802218182703755014939730861701672292703666099514619983088822319 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082E2LogY ^ 2) * q11EdgeS003G020082E2LogH3)) = N3.frac (2117842975083885922579667123690825146229311174048976949101328105451448333344) (10566914116279011090913518775074698654308508361463518330497573099915444111595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10566914116279011090913518775074698654308508361463518330497573099915444111595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10566914116279011090913518775074698654308508361463518330497573099915444111595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2117842975083885922579667123690825146229311174048976949101328105451448333344 : Int) * 10566914116279011090913518775074698654308508361463518330497573099915444111595 = (2117842975083885922579667123690825146229311174048976949101328105451448333344 : Int) * 10566914116279011090913518775074698654308508361463518330497573099915444111595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082E2LogY ^ 2) * q11EdgeS003G020082E2LogH3)) = q11EdgeS003G020082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082E2LogY ^ 2) 2 3 q11EdgeS003G020082E2LogH3 q11EdgeS003G020082E2LogH2 q11EdgeS003G020082E2LogH3_exact hBridge32
theorem q11EdgeS003G020082E2LogH1_exact : hsum (q11EdgeS003G020082E2LogY ^ 2) 1 5 = q11EdgeS003G020082E2LogH1 := by
  have hBridge1 : q11EdgeS003G020082E2LogY = N3.frac (-113245088543) (2085778167009) := rfl
  have hInt2 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113245088543 : Int) * (-113245088543 : Int) * (4350470561971423896006081 : Int) = (12824450079111909862849 : Int) * 2085778167009 * 2085778167009 := rfl
  have hBridge6 : (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) = N3.frac (12824450079111909862849) (4350470561971423896006081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E2LogY ^ 2) = (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) := pow_two q11EdgeS003G020082E2LogY
  have hBridge8 : (q11EdgeS003G020082E2LogY ^ 2) = N3.frac (12824450079111909862849) (4350470561971423896006081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082E2LogH1 = N3.frac (15350843102760068307638054292254999806202069992077255812191722447363704082647056028483542099927740121) (45971048793752121492809169409586770345511538003834940993271877530953078930967259986271459489762609195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082E2LogH2 = N3.frac (2117842975083885922579667123690825146229311174048976949101328105451448333344) (10566914116279011090913518775074698654308508361463518330497573099915444111595) := rfl
  have hInt19 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10566914116279011090913518775074698654308508361463518330497573099915444111595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45971048793752121492809169409586770345511538003834940993271877530953078930967259986271459489762609195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12824450079111909862849 : Int) * (2117842975083885922579667123690825146229311174048976949101328105451448333344 : Int) * (45971048793752121492809169409586770345511538003834940993271877530953078930967259986271459489762609195 : Int) = (27160171509361143368331155726076357698223990798942147767763270379344438991302699726388936673537056 : Int) * 4350470561971423896006081 * 10566914116279011090913518775074698654308508361463518330497573099915444111595 := rfl
  have hBridge23 : ((q11EdgeS003G020082E2LogY ^ 2) * q11EdgeS003G020082E2LogH2) = N3.frac (27160171509361143368331155726076357698223990798942147767763270379344438991302699726388936673537056) (45971048793752121492809169409586770345511538003834940993271877530953078930967259986271459489762609195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45971048793752121492809169409586770345511538003834940993271877530953078930967259986271459489762609195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45971048793752121492809169409586770345511538003834940993271877530953078930967259986271459489762609195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45971048793752121492809169409586770345511538003834940993271877530953078930967259986271459489762609195 + (27160171509361143368331155726076357698223990798942147767763270379344438991302699726388936673537056 : Int) * 3) * (45971048793752121492809169409586770345511538003834940993271877530953078930967259986271459489762609195 : Int) = (15350843102760068307638054292254999806202069992077255812191722447363704082647056028483542099927740121 : Int) * 3 * 45971048793752121492809169409586770345511538003834940993271877530953078930967259986271459489762609195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082E2LogY ^ 2) * q11EdgeS003G020082E2LogH2)) = N3.frac (15350843102760068307638054292254999806202069992077255812191722447363704082647056028483542099927740121) (45971048793752121492809169409586770345511538003834940993271877530953078930967259986271459489762609195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45971048793752121492809169409586770345511538003834940993271877530953078930967259986271459489762609195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45971048793752121492809169409586770345511538003834940993271877530953078930967259986271459489762609195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15350843102760068307638054292254999806202069992077255812191722447363704082647056028483542099927740121 : Int) * 45971048793752121492809169409586770345511538003834940993271877530953078930967259986271459489762609195 = (15350843102760068307638054292254999806202069992077255812191722447363704082647056028483542099927740121 : Int) * 45971048793752121492809169409586770345511538003834940993271877530953078930967259986271459489762609195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082E2LogY ^ 2) * q11EdgeS003G020082E2LogH2)) = q11EdgeS003G020082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082E2LogY ^ 2) 1 4 q11EdgeS003G020082E2LogH2 q11EdgeS003G020082E2LogH1 q11EdgeS003G020082E2LogH2_exact hBridge32
theorem q11EdgeS003G020082E2LogH0_exact : hsum (q11EdgeS003G020082E2LogY ^ 2) 0 6 = q11EdgeS003G020082E2LogH0 := by
  have hBridge1 : q11EdgeS003G020082E2LogY = N3.frac (-113245088543) (2085778167009) := rfl
  have hInt2 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113245088543 : Int) * (-113245088543 : Int) * (4350470561971423896006081 : Int) = (12824450079111909862849 : Int) * 2085778167009 * 2085778167009 := rfl
  have hBridge6 : (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) = N3.frac (12824450079111909862849) (4350470561971423896006081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E2LogY ^ 2) = (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) := pow_two q11EdgeS003G020082E2LogY
  have hBridge8 : (q11EdgeS003G020082E2LogY ^ 2) = N3.frac (12824450079111909862849) (4350470561971423896006081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082E2LogH0 = N3.frac (200192560601214166482346181612323199113946089923781502693417017859142127687941415847647817923138891125046197629898321771179524) (199995694480170540608474000973793821546398317329790397405509859250824333496015802640688705082004251780523291079489570146514795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082E2LogH1 = N3.frac (15350843102760068307638054292254999806202069992077255812191722447363704082647056028483542099927740121) (45971048793752121492809169409586770345511538003834940993271877530953078930967259986271459489762609195) := rfl
  have hInt19 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45971048793752121492809169409586770345511538003834940993271877530953078930967259986271459489762609195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (199995694480170540608474000973793821546398317329790397405509859250824333496015802640688705082004251780523291079489570146514795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12824450079111909862849 : Int) * (15350843102760068307638054292254999806202069992077255812191722447363704082647056028483542099927740121 : Int) * (199995694480170540608474000973793821546398317329790397405509859250824333496015802640688705082004251780523291079489570146514795 : Int) = (196866121043625873872180638529377567547772593991105287907158608317794191925613206959112841134639344522906550408751624664729 : Int) * 4350470561971423896006081 * 45971048793752121492809169409586770345511538003834940993271877530953078930967259986271459489762609195 := rfl
  have hBridge23 : ((q11EdgeS003G020082E2LogY ^ 2) * q11EdgeS003G020082E2LogH1) = N3.frac (196866121043625873872180638529377567547772593991105287907158608317794191925613206959112841134639344522906550408751624664729) (199995694480170540608474000973793821546398317329790397405509859250824333496015802640688705082004251780523291079489570146514795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (199995694480170540608474000973793821546398317329790397405509859250824333496015802640688705082004251780523291079489570146514795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (199995694480170540608474000973793821546398317329790397405509859250824333496015802640688705082004251780523291079489570146514795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 199995694480170540608474000973793821546398317329790397405509859250824333496015802640688705082004251780523291079489570146514795 + (196866121043625873872180638529377567547772593991105287907158608317794191925613206959112841134639344522906550408751624664729 : Int) * 1) * (199995694480170540608474000973793821546398317329790397405509859250824333496015802640688705082004251780523291079489570146514795 : Int) = (200192560601214166482346181612323199113946089923781502693417017859142127687941415847647817923138891125046197629898321771179524 : Int) * 1 * 199995694480170540608474000973793821546398317329790397405509859250824333496015802640688705082004251780523291079489570146514795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082E2LogY ^ 2) * q11EdgeS003G020082E2LogH1)) = N3.frac (200192560601214166482346181612323199113946089923781502693417017859142127687941415847647817923138891125046197629898321771179524) (199995694480170540608474000973793821546398317329790397405509859250824333496015802640688705082004251780523291079489570146514795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (199995694480170540608474000973793821546398317329790397405509859250824333496015802640688705082004251780523291079489570146514795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (199995694480170540608474000973793821546398317329790397405509859250824333496015802640688705082004251780523291079489570146514795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200192560601214166482346181612323199113946089923781502693417017859142127687941415847647817923138891125046197629898321771179524 : Int) * 199995694480170540608474000973793821546398317329790397405509859250824333496015802640688705082004251780523291079489570146514795 = (200192560601214166482346181612323199113946089923781502693417017859142127687941415847647817923138891125046197629898321771179524 : Int) * 199995694480170540608474000973793821546398317329790397405509859250824333496015802640688705082004251780523291079489570146514795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082E2LogY ^ 2) * q11EdgeS003G020082E2LogH1)) = q11EdgeS003G020082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082E2LogY ^ 2) 0 5 q11EdgeS003G020082E2LogH1 q11EdgeS003G020082E2LogH0 q11EdgeS003G020082E2LogH1_exact hBridge32
theorem q11EdgeS003G020082E2LogP0_exact : (q11EdgeS003G020082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G020082E2LogP0 := by
  have hBridge1 : q11EdgeS003G020082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G020082E2LogP1_exact : (q11EdgeS003G020082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G020082E2LogP1 := by
  have hBridge1 : q11EdgeS003G020082E2LogP1 = N3.frac (12824450079111909862849) (4350470561971423896006081) := rfl
  have hBridge2 : q11EdgeS003G020082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082E2LogY = N3.frac (-113245088543) (2085778167009) := rfl
  have hInt4 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113245088543 : Int) * (-113245088543 : Int) * (4350470561971423896006081 : Int) = (12824450079111909862849 : Int) * 2085778167009 * 2085778167009 := rfl
  have hBridge8 : (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) = N3.frac (12824450079111909862849) (4350470561971423896006081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E2LogY ^ 2) = (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) := pow_two q11EdgeS003G020082E2LogY
  have hBridge10 : (q11EdgeS003G020082E2LogY ^ 2) = N3.frac (12824450079111909862849) (4350470561971423896006081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12824450079111909862849 : Int) * (4350470561971423896006081 : Int) = (12824450079111909862849 : Int) * 1 * 4350470561971423896006081 := rfl
  have hBridge15 : (q11EdgeS003G020082E2LogP0 * (q11EdgeS003G020082E2LogY ^ 2)) = N3.frac (12824450079111909862849) (4350470561971423896006081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12824450079111909862849 : Int) * 4350470561971423896006081 = (12824450079111909862849 : Int) * 4350470561971423896006081 := rfl
  have hBridge19 : (q11EdgeS003G020082E2LogP0 * (q11EdgeS003G020082E2LogY ^ 2)) = q11EdgeS003G020082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E2LogY ^ 2) 0 q11EdgeS003G020082E2LogP0 q11EdgeS003G020082E2LogP1 q11EdgeS003G020082E2LogP0_exact hBridge19
theorem q11EdgeS003G020082E2LogP2_exact : (q11EdgeS003G020082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G020082E2LogP2 := by
  have hBridge1 : q11EdgeS003G020082E2LogP2 = N3.frac (164466519831633471139921998247544881990396801) (18926594110579956845596426120694515273423188978561) := rfl
  have hBridge2 : q11EdgeS003G020082E2LogP1 = N3.frac (12824450079111909862849) (4350470561971423896006081) := rfl
  have hBridge3 : q11EdgeS003G020082E2LogY = N3.frac (-113245088543) (2085778167009) := rfl
  have hInt4 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113245088543 : Int) * (-113245088543 : Int) * (4350470561971423896006081 : Int) = (12824450079111909862849 : Int) * 2085778167009 * 2085778167009 := rfl
  have hBridge8 : (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) = N3.frac (12824450079111909862849) (4350470561971423896006081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E2LogY ^ 2) = (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) := pow_two q11EdgeS003G020082E2LogY
  have hBridge10 : (q11EdgeS003G020082E2LogY ^ 2) = N3.frac (12824450079111909862849) (4350470561971423896006081) := hBridge9.trans hBridge8
  have hInt11 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18926594110579956845596426120694515273423188978561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12824450079111909862849 : Int) * (12824450079111909862849 : Int) * (18926594110579956845596426120694515273423188978561 : Int) = (164466519831633471139921998247544881990396801 : Int) * 4350470561971423896006081 * 4350470561971423896006081 := rfl
  have hBridge15 : (q11EdgeS003G020082E2LogP1 * (q11EdgeS003G020082E2LogY ^ 2)) = N3.frac (164466519831633471139921998247544881990396801) (18926594110579956845596426120694515273423188978561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18926594110579956845596426120694515273423188978561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18926594110579956845596426120694515273423188978561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164466519831633471139921998247544881990396801 : Int) * 18926594110579956845596426120694515273423188978561 = (164466519831633471139921998247544881990396801 : Int) * 18926594110579956845596426120694515273423188978561 := rfl
  have hBridge19 : (q11EdgeS003G020082E2LogP1 * (q11EdgeS003G020082E2LogY ^ 2)) = q11EdgeS003G020082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E2LogY ^ 2) 1 q11EdgeS003G020082E2LogP1 q11EdgeS003G020082E2LogP2 q11EdgeS003G020082E2LogP1_exact hBridge19
theorem q11EdgeS003G020082E2LogP3_exact : (q11EdgeS003G020082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G020082E2LogP3 := by
  have hBridge1 : q11EdgeS003G020082E2LogP3 = N3.frac (2109192673266052361337027330806471293910230697920314475134998346049) (82339590516459826682443003442140508994611753465949493484396673505834629441) := rfl
  have hBridge2 : q11EdgeS003G020082E2LogP2 = N3.frac (164466519831633471139921998247544881990396801) (18926594110579956845596426120694515273423188978561) := rfl
  have hBridge3 : q11EdgeS003G020082E2LogY = N3.frac (-113245088543) (2085778167009) := rfl
  have hInt4 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113245088543 : Int) * (-113245088543 : Int) * (4350470561971423896006081 : Int) = (12824450079111909862849 : Int) * 2085778167009 * 2085778167009 := rfl
  have hBridge8 : (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) = N3.frac (12824450079111909862849) (4350470561971423896006081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E2LogY ^ 2) = (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) := pow_two q11EdgeS003G020082E2LogY
  have hBridge10 : (q11EdgeS003G020082E2LogY ^ 2) = N3.frac (12824450079111909862849) (4350470561971423896006081) := hBridge9.trans hBridge8
  have hInt11 : (18926594110579956845596426120694515273423188978561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (82339590516459826682443003442140508994611753465949493484396673505834629441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (164466519831633471139921998247544881990396801 : Int) * (12824450079111909862849 : Int) * (82339590516459826682443003442140508994611753465949493484396673505834629441 : Int) = (2109192673266052361337027330806471293910230697920314475134998346049 : Int) * 18926594110579956845596426120694515273423188978561 * 4350470561971423896006081 := rfl
  have hBridge15 : (q11EdgeS003G020082E2LogP2 * (q11EdgeS003G020082E2LogY ^ 2)) = N3.frac (2109192673266052361337027330806471293910230697920314475134998346049) (82339590516459826682443003442140508994611753465949493484396673505834629441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82339590516459826682443003442140508994611753465949493484396673505834629441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (82339590516459826682443003442140508994611753465949493484396673505834629441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2109192673266052361337027330806471293910230697920314475134998346049 : Int) * 82339590516459826682443003442140508994611753465949493484396673505834629441 = (2109192673266052361337027330806471293910230697920314475134998346049 : Int) * 82339590516459826682443003442140508994611753465949493484396673505834629441 := rfl
  have hBridge19 : (q11EdgeS003G020082E2LogP2 * (q11EdgeS003G020082E2LogY ^ 2)) = q11EdgeS003G020082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E2LogY ^ 2) 2 q11EdgeS003G020082E2LogP2 q11EdgeS003G020082E2LogP3 q11EdgeS003G020082E2LogP2_exact hBridge19
theorem q11EdgeS003G020082E2LogP4_exact : (q11EdgeS003G020082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G020082E2LogP4 := by
  have hBridge1 : q11EdgeS003G020082E2LogP4 = N3.frac (27049236145529085856154096286831089237754207047915551592672085017096274473537185431033601) (358215964626639907736175346048728080614375620809103436311209435306127887773770857035881502517630721) := rfl
  have hBridge2 : q11EdgeS003G020082E2LogP3 = N3.frac (2109192673266052361337027330806471293910230697920314475134998346049) (82339590516459826682443003442140508994611753465949493484396673505834629441) := rfl
  have hBridge3 : q11EdgeS003G020082E2LogY = N3.frac (-113245088543) (2085778167009) := rfl
  have hInt4 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113245088543 : Int) * (-113245088543 : Int) * (4350470561971423896006081 : Int) = (12824450079111909862849 : Int) * 2085778167009 * 2085778167009 := rfl
  have hBridge8 : (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) = N3.frac (12824450079111909862849) (4350470561971423896006081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E2LogY ^ 2) = (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) := pow_two q11EdgeS003G020082E2LogY
  have hBridge10 : (q11EdgeS003G020082E2LogY ^ 2) = N3.frac (12824450079111909862849) (4350470561971423896006081) := hBridge9.trans hBridge8
  have hInt11 : (82339590516459826682443003442140508994611753465949493484396673505834629441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (358215964626639907736175346048728080614375620809103436311209435306127887773770857035881502517630721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2109192673266052361337027330806471293910230697920314475134998346049 : Int) * (12824450079111909862849 : Int) * (358215964626639907736175346048728080614375620809103436311209435306127887773770857035881502517630721 : Int) = (27049236145529085856154096286831089237754207047915551592672085017096274473537185431033601 : Int) * 82339590516459826682443003442140508994611753465949493484396673505834629441 * 4350470561971423896006081 := rfl
  have hBridge15 : (q11EdgeS003G020082E2LogP3 * (q11EdgeS003G020082E2LogY ^ 2)) = N3.frac (27049236145529085856154096286831089237754207047915551592672085017096274473537185431033601) (358215964626639907736175346048728080614375620809103436311209435306127887773770857035881502517630721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (358215964626639907736175346048728080614375620809103436311209435306127887773770857035881502517630721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (358215964626639907736175346048728080614375620809103436311209435306127887773770857035881502517630721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27049236145529085856154096286831089237754207047915551592672085017096274473537185431033601 : Int) * 358215964626639907736175346048728080614375620809103436311209435306127887773770857035881502517630721 = (27049236145529085856154096286831089237754207047915551592672085017096274473537185431033601 : Int) * 358215964626639907736175346048728080614375620809103436311209435306127887773770857035881502517630721 := rfl
  have hBridge19 : (q11EdgeS003G020082E2LogP3 * (q11EdgeS003G020082E2LogY ^ 2)) = q11EdgeS003G020082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E2LogY ^ 2) 3 q11EdgeS003G020082E2LogP3 q11EdgeS003G020082E2LogP4 q11EdgeS003G020082E2LogP3_exact hBridge19
theorem q11EdgeS003G020082E2LogP5_exact : (q11EdgeS003G020082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G020082E2LogP5 := by
  have hBridge1 : q11EdgeS003G020082E2LogP5 = N3.frac (346891578626447216911969556164527119692841797719649305671477075068665150070453753007018919497592930236220589249) (1558408008936393822923174033562029778283623251920444655107869033123306494774149111485886013626007156731350320099918728414401) := rfl
  have hBridge2 : q11EdgeS003G020082E2LogP4 = N3.frac (27049236145529085856154096286831089237754207047915551592672085017096274473537185431033601) (358215964626639907736175346048728080614375620809103436311209435306127887773770857035881502517630721) := rfl
  have hBridge3 : q11EdgeS003G020082E2LogY = N3.frac (-113245088543) (2085778167009) := rfl
  have hInt4 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113245088543 : Int) * (-113245088543 : Int) * (4350470561971423896006081 : Int) = (12824450079111909862849 : Int) * 2085778167009 * 2085778167009 := rfl
  have hBridge8 : (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) = N3.frac (12824450079111909862849) (4350470561971423896006081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E2LogY ^ 2) = (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) := pow_two q11EdgeS003G020082E2LogY
  have hBridge10 : (q11EdgeS003G020082E2LogY ^ 2) = N3.frac (12824450079111909862849) (4350470561971423896006081) := hBridge9.trans hBridge8
  have hInt11 : (358215964626639907736175346048728080614375620809103436311209435306127887773770857035881502517630721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1558408008936393822923174033562029778283623251920444655107869033123306494774149111485886013626007156731350320099918728414401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27049236145529085856154096286831089237754207047915551592672085017096274473537185431033601 : Int) * (12824450079111909862849 : Int) * (1558408008936393822923174033562029778283623251920444655107869033123306494774149111485886013626007156731350320099918728414401 : Int) = (346891578626447216911969556164527119692841797719649305671477075068665150070453753007018919497592930236220589249 : Int) * 358215964626639907736175346048728080614375620809103436311209435306127887773770857035881502517630721 * 4350470561971423896006081 := rfl
  have hBridge15 : (q11EdgeS003G020082E2LogP4 * (q11EdgeS003G020082E2LogY ^ 2)) = N3.frac (346891578626447216911969556164527119692841797719649305671477075068665150070453753007018919497592930236220589249) (1558408008936393822923174033562029778283623251920444655107869033123306494774149111485886013626007156731350320099918728414401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1558408008936393822923174033562029778283623251920444655107869033123306494774149111485886013626007156731350320099918728414401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1558408008936393822923174033562029778283623251920444655107869033123306494774149111485886013626007156731350320099918728414401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (346891578626447216911969556164527119692841797719649305671477075068665150070453753007018919497592930236220589249 : Int) * 1558408008936393822923174033562029778283623251920444655107869033123306494774149111485886013626007156731350320099918728414401 = (346891578626447216911969556164527119692841797719649305671477075068665150070453753007018919497592930236220589249 : Int) * 1558408008936393822923174033562029778283623251920444655107869033123306494774149111485886013626007156731350320099918728414401 := rfl
  have hBridge19 : (q11EdgeS003G020082E2LogP4 * (q11EdgeS003G020082E2LogY ^ 2)) = q11EdgeS003G020082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E2LogY ^ 2) 4 q11EdgeS003G020082E2LogP4 q11EdgeS003G020082E2LogP5 q11EdgeS003G020082E2LogP4_exact hBridge19
theorem q11EdgeS003G020082E2LogP6_exact : (q11EdgeS003G020082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G020082E2LogP6 := by
  have hBridge1 : q11EdgeS003G020082E2LogP6 = N3.frac (4448693732959196311403596918448521023479343080944025490560729878161104791567759482518600751891613103093064421264132071985965553910401) (6779808166418281027737586780447942557034317612081365381535073049958669448857142448489684466040868340450483185337333709271799260685171927713783972481) := rfl
  have hBridge2 : q11EdgeS003G020082E2LogP5 = N3.frac (346891578626447216911969556164527119692841797719649305671477075068665150070453753007018919497592930236220589249) (1558408008936393822923174033562029778283623251920444655107869033123306494774149111485886013626007156731350320099918728414401) := rfl
  have hBridge3 : q11EdgeS003G020082E2LogY = N3.frac (-113245088543) (2085778167009) := rfl
  have hInt4 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113245088543 : Int) * (-113245088543 : Int) * (4350470561971423896006081 : Int) = (12824450079111909862849 : Int) * 2085778167009 * 2085778167009 := rfl
  have hBridge8 : (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) = N3.frac (12824450079111909862849) (4350470561971423896006081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E2LogY ^ 2) = (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) := pow_two q11EdgeS003G020082E2LogY
  have hBridge10 : (q11EdgeS003G020082E2LogY ^ 2) = N3.frac (12824450079111909862849) (4350470561971423896006081) := hBridge9.trans hBridge8
  have hInt11 : (1558408008936393822923174033562029778283623251920444655107869033123306494774149111485886013626007156731350320099918728414401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6779808166418281027737586780447942557034317612081365381535073049958669448857142448489684466040868340450483185337333709271799260685171927713783972481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (346891578626447216911969556164527119692841797719649305671477075068665150070453753007018919497592930236220589249 : Int) * (12824450079111909862849 : Int) * (6779808166418281027737586780447942557034317612081365381535073049958669448857142448489684466040868340450483185337333709271799260685171927713783972481 : Int) = (4448693732959196311403596918448521023479343080944025490560729878161104791567759482518600751891613103093064421264132071985965553910401 : Int) * 1558408008936393822923174033562029778283623251920444655107869033123306494774149111485886013626007156731350320099918728414401 * 4350470561971423896006081 := rfl
  have hBridge15 : (q11EdgeS003G020082E2LogP5 * (q11EdgeS003G020082E2LogY ^ 2)) = N3.frac (4448693732959196311403596918448521023479343080944025490560729878161104791567759482518600751891613103093064421264132071985965553910401) (6779808166418281027737586780447942557034317612081365381535073049958669448857142448489684466040868340450483185337333709271799260685171927713783972481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6779808166418281027737586780447942557034317612081365381535073049958669448857142448489684466040868340450483185337333709271799260685171927713783972481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6779808166418281027737586780447942557034317612081365381535073049958669448857142448489684466040868340450483185337333709271799260685171927713783972481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4448693732959196311403596918448521023479343080944025490560729878161104791567759482518600751891613103093064421264132071985965553910401 : Int) * 6779808166418281027737586780447942557034317612081365381535073049958669448857142448489684466040868340450483185337333709271799260685171927713783972481 = (4448693732959196311403596918448521023479343080944025490560729878161104791567759482518600751891613103093064421264132071985965553910401 : Int) * 6779808166418281027737586780447942557034317612081365381535073049958669448857142448489684466040868340450483185337333709271799260685171927713783972481 := rfl
  have hBridge19 : (q11EdgeS003G020082E2LogP5 * (q11EdgeS003G020082E2LogY ^ 2)) = q11EdgeS003G020082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E2LogY ^ 2) 5 q11EdgeS003G020082E2LogP5 q11EdgeS003G020082E2LogP6 q11EdgeS003G020082E2LogP5_exact hBridge19
def q11EdgeS003G020082E2LogPositive : QI := ⟨((-821878952027 : Rat) / 549755813888), ((-410939476013 : Rat) / 274877906944)⟩
theorem q11EdgeS003G020082E2LogPositive_exact : logPos q11EdgeS003G020082E2LogArgument q11EdgeS003G020082E2LogK = q11EdgeS003G020082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G020082E2LogArgument q11EdgeS003G020082E2LogK q11EdgeS003G020082E2LogDown q11EdgeS003G020082E2LogUp q11EdgeS003G020082E2LogY q11EdgeS003G020082E2LogH0 q11EdgeS003G020082E2LogP6 q11EdgeS003G020082E2LogPositive
    q11EdgeS003G020082E2LogDown_exact q11EdgeS003G020082E2LogUp_exact q11EdgeS003G020082E2LogY_exact q11EdgeS003G020082E2LogH0_exact q11EdgeS003G020082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082E2LogDown = N3.frac (986266539233) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G020082E2LogUp = N3.frac (493133269617) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G020082E2LogY = N3.frac (-113245088543) (2085778167009) := rfl
  have hBridge7 : q11EdgeS003G020082E2LogH0 = N3.frac (200192560601214166482346181612323199113946089923781502693417017859142127687941415847647817923138891125046197629898321771179524) (199995694480170540608474000973793821546398317329790397405509859250824333496015802640688705082004251780523291079489570146514795) := rfl
  have hBridge8 : q11EdgeS003G020082E2LogP6 = N3.frac (4448693732959196311403596918448521023479343080944025490560729878161104791567759482518600751891613103093064421264132071985965553910401) (6779808166418281027737586780447942557034317612081365381535073049958669448857142448489684466040868340450483185337333709271799260685171927713783972481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (986266539233 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 986266539232 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G020082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2085778167009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2085778167008 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-113245088543 : Int) * 1 < (0 : Int) * 2085778167009 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113245088542 rfl
  have hBridge16 : q11EdgeS003G020082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G020082E2LogY) = N3.frac (113245088543) (2085778167009) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-113245088543) (2085778167009))
  have hInt18 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (199995694480170540608474000973793821546398317329790397405509859250824333496015802640688705082004251780523291079489570146514795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (417146653042542089288063501283752158149735932165932134450634023505261960291573961636393589127312611310724394634609916535530956684799398155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-113245088543 : Int) * (200192560601214166482346181612323199113946089923781502693417017859142127687941415847647817923138891125046197629898321771179524 : Int) * (417146653042542089288063501283752158149735932165932134450634023505261960291573961636393589127312611310724394634609916535530956684799398155 : Int) = (-22670824250934391596599236183065499183591844099547276393901603170681562552042337511063660538986606093942693535563312193064329780928593532 : Int) * 2085778167009 * 199995694480170540608474000973793821546398317329790397405509859250824333496015802640688705082004251780523291079489570146514795 := rfl
  have hBridge22 : (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogH0) = N3.frac (-22670824250934391596599236183065499183591844099547276393901603170681562552042337511063660538986606093942693535563312193064329780928593532) (417146653042542089288063501283752158149735932165932134450634023505261960291573961636393589127312611310724394634609916535530956684799398155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (417146653042542089288063501283752158149735932165932134450634023505261960291573961636393589127312611310724394634609916535530956684799398155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (417146653042542089288063501283752158149735932165932134450634023505261960291573961636393589127312611310724394634609916535530956684799398155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-22670824250934391596599236183065499183591844099547276393901603170681562552042337511063660538986606093942693535563312193064329780928593532 : Int) * (417146653042542089288063501283752158149735932165932134450634023505261960291573961636393589127312611310724394634609916535530956684799398155 : Int) = (-45341648501868783193198472366130998367183688199094552787803206341363125104084675022127321077973212187885387071126624386128659561857187064 : Int) * 1 * 417146653042542089288063501283752158149735932165932134450634023505261960291573961636393589127312611310724394634609916535530956684799398155 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogH0)) = N3.frac (-45341648501868783193198472366130998367183688199094552787803206341363125104084675022127321077973212187885387071126624386128659561857187064) (417146653042542089288063501283752158149735932165932134450634023505261960291573961636393589127312611310724394634609916535530956684799398155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6779808166418281027737586780447942557034317612081365381535073049958669448857142448489684466040868340450483185337333709271799260685171927713783972481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14141175850024571430823144441175779346556363428036196198864212600787708646245778846108420266023503274427508587641279529460280370127319260812879382104822678079329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (113245088543 : Int) * (4448693732959196311403596918448521023479343080944025490560729878161104791567759482518600751891613103093064421264132071985965553910401 : Int) * (14141175850024571430823144441175779346556363428036196198864212600787708646245778846108420266023503274427508587641279529460280370127319260812879382104822678079329 : Int) = (503792715689653383691019333638384713491315189132980582705398865771059914139792482381946802792432100598873067555259688482096719005931401133635743 : Int) * 2085778167009 * 6779808166418281027737586780447942557034317612081365381535073049958669448857142448489684466040868340450483185337333709271799260685171927713783972481 := rfl
  have hBridge32 : ((-q11EdgeS003G020082E2LogY) * q11EdgeS003G020082E2LogP6) = N3.frac (503792715689653383691019333638384713491315189132980582705398865771059914139792482381946802792432100598873067555259688482096719005931401133635743) (14141175850024571430823144441175779346556363428036196198864212600787708646245778846108420266023503274427508587641279529460280370127319260812879382104822678079329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2085778167009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-113245088543 : Int) * (-113245088543 : Int) * (4350470561971423896006081 : Int) = (12824450079111909862849 : Int) * 2085778167009 * 2085778167009 := rfl
  have hBridge37 : (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) = N3.frac (12824450079111909862849) (4350470561971423896006081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G020082E2LogY ^ 2) = (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogY) := pow_two q11EdgeS003G020082E2LogY
  have hBridge39 : (q11EdgeS003G020082E2LogY ^ 2) = N3.frac (12824450079111909862849) (4350470561971423896006081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4350470561971423896006081 - (12824450079111909862849 : Int) * 1) * (4350470561971423896006081 : Int) = (4337646111892311986143232 : Int) * 1 * 4350470561971423896006081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G020082E2LogY ^ 2)) = N3.frac (4337646111892311986143232) (4350470561971423896006081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14141175850024571430823144441175779346556363428036196198864212600787708646245778846108420266023503274427508587641279529460280370127319260812879382104822678079329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4350470561971423896006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14099490059679537425794097366137571795404561332644935120615861987096653397790387645093758673871898655050772981135429283745672543132580862165871341601324466700288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4337646111892311986143232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (503792715689653383691019333638384713491315189132980582705398865771059914139792482381946802792432100598873067555259688482096719005931401133635743 : Int) * 4350470561971423896006081 * (14099490059679537425794097366137571795404561332644935120615861987096653397790387645093758673871898655050772981135429283745672543132580862165871341601324466700288 : Int) = (503792715689653383691019333638384713491315189132980582705398865771059914139792482381946802792432100598873067555259688482096719005931401133635743 : Int) * 14141175850024571430823144441175779346556363428036196198864212600787708646245778846108420266023503274427508587641279529460280370127319260812879382104822678079329 * (4337646111892311986143232 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G020082E2LogY) * q11EdgeS003G020082E2LogP6) / ((1 : Rat) - (q11EdgeS003G020082E2LogY ^ 2))) = N3.frac (503792715689653383691019333638384713491315189132980582705398865771059914139792482381946802792432100598873067555259688482096719005931401133635743) (14099490059679537425794097366137571795404561332644935120615861987096653397790387645093758673871898655050772981135429283745672543132580862165871341601324466700288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14099490059679537425794097366137571795404561332644935120615861987096653397790387645093758673871898655050772981135429283745672543132580862165871341601324466700288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7049745029839768712897048683068785897702280666322467560307930993548326698895193822546879336935949327525386490567714641872836271566290431082935670800662233350144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (503792715689653383691019333638384713491315189132980582705398865771059914139792482381946802792432100598873067555259688482096719005931401133635743 : Int) * (7049745029839768712897048683068785897702280666322467560307930993548326698895193822546879336935949327525386490567714641872836271566290431082935670800662233350144 : Int) = (503792715689653383691019333638384713491315189132980582705398865771059914139792482381946802792432100598873067555259688482096719005931401133635743 : Int) * 1 * 14099490059679537425794097366137571795404561332644935120615861987096653397790387645093758673871898655050772981135429283745672543132580862165871341601324466700288 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G020082E2LogY) * q11EdgeS003G020082E2LogP6) / ((1 : Rat) - (q11EdgeS003G020082E2LogY ^ 2)))) = N3.frac (503792715689653383691019333638384713491315189132980582705398865771059914139792482381946802792432100598873067555259688482096719005931401133635743) (7049745029839768712897048683068785897702280666322467560307930993548326698895193822546879336935949327525386490567714641872836271566290431082935670800662233350144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G020082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G020082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G020082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G020082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((493133269617 : Int) * 1099511627776 - (986266539233 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G020082E2LogUp - q11EdgeS003G020082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (986266539233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (986266539233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (986266539233 : Int) = (1 : Int) * 1099511627776 * (986266539233 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G020082E2LogUp - q11EdgeS003G020082E2LogDown) / q11EdgeS003G020082E2LogDown) = N3.frac (1) (986266539233) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (417146653042542089288063501283752158149735932165932134450634023505261960291573961636393589127312611310724394634609916535530956684799398155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7049745029839768712897048683068785897702280666322467560307930993548326698895193822546879336935949327525386490567714641872836271566290431082935670800662233350144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2714151836488310954465363742981482570615378056534150010718553432516105779074649621680548544720340491097273798868570137121041964553021815966930233258254959839805440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-45341648501868783193198472366130998367183688199094552787803206341363125104084675022127321077973212187885387071126624386128659561857187064 : Int) * 7049745029839768712897048683068785897702280666322467560307930993548326698895193822546879336935949327525386490567714641872836271566290431082935670800662233350144 - (503792715689653383691019333638384713491315189132980582705398865771059914139792482381946802792432100598873067555259688482096719005931401133635743 : Int) * 417146653042542089288063501283752158149735932165932134450634023505261960291573961636393589127312611310724394634609916535530956684799398155) * (2714151836488310954465363742981482570615378056534150010718553432516105779074649621680548544720340491097273798868570137121041964553021815966930233258254959839805440 : Int) = (-295014037996378694080181063942805391003660974311968478891096912269439628567170592533928627975284884446030268312779365560570504352830408309424464345312353032087327 : Int) * 417146653042542089288063501283752158149735932165932134450634023505261960291573961636393589127312611310724394634609916535530956684799398155 * 7049745029839768712897048683068785897702280666322467560307930993548326698895193822546879336935949327525386490567714641872836271566290431082935670800662233350144 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082E2LogY) * q11EdgeS003G020082E2LogP6) / ((1 : Rat) - (q11EdgeS003G020082E2LogY ^ 2))))) = N3.frac (-295014037996378694080181063942805391003660974311968478891096912269439628567170592533928627975284884446030268312779365560570504352830408309424464345312353032087327) (2714151836488310954465363742981482570615378056534150010718553432516105779074649621680548544720340491097273798868570137121041964553021815966930233258254959839805440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G020082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2714151836488310954465363742981482570615378056534150010718553432516105779074649621680548544720340491097273798868570137121041964553021815966930233258254959839805440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (258841689728575797506843923853061921178376966145911217758040755511866166980233156364493231269868897542693500410897268020729252295782262417500518155885215744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-295014037996378694080181063942805391003660974311968478891096912269439628567170592533928627975284884446030268312779365560570504352830408309424464345312353032087327 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 2714151836488310954465363742981482570615378056534150010718553432516105779074649621680548544720340491097273798868570137121041964553021815966930233258254959839805440) * (258841689728575797506843923853061921178376966145911217758040755511866166980233156364493231269868897542693500410897268020729252295782262417500518155885215744000000000000000000000 : Int) = (-386965505995113330455922324758828953050749880890677031251362927627183391173263268233351904057598445566617248553429282303175852263160470377134949764416659539686306719759411013359 : Int) * 2714151836488310954465363742981482570615378056534150010718553432516105779074649621680548544720340491097273798868570137121041964553021815966930233258254959839805440 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082E2LogY) * q11EdgeS003G020082E2LogP6) / ((1 : Rat) - (q11EdgeS003G020082E2LogY ^ 2))))) + ((q11EdgeS003G020082E2LogK : Rat) * L2.hi)) = N3.frac (-386965505995113330455922324758828953050749880890677031251362927627183391173263268233351904057598445566617248553429282303175852263160470377134949764416659539686306719759411013359) (258841689728575797506843923853061921178376966145911217758040755511866166980233156364493231269868897542693500410897268020729252295782262417500518155885215744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (417146653042542089288063501283752158149735932165932134450634023505261960291573961636393589127312611310724394634609916535530956684799398155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7049745029839768712897048683068785897702280666322467560307930993548326698895193822546879336935949327525386490567714641872836271566290431082935670800662233350144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2714151836488310954465363742981482570615378056534150010718553432516105779074649621680548544720340491097273798868570137121041964553021815966930233258254959839805440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-45341648501868783193198472366130998367183688199094552787803206341363125104084675022127321077973212187885387071126624386128659561857187064 : Int) * 7049745029839768712897048683068785897702280666322467560307930993548326698895193822546879336935949327525386490567714641872836271566290431082935670800662233350144 + (503792715689653383691019333638384713491315189132980582705398865771059914139792482381946802792432100598873067555259688482096719005931401133635743 : Int) * 417146653042542089288063501283752158149735932165932134450634023505261960291573961636393589127312611310724394634609916535530956684799398155) * (2714151836488310954465363742981482570615378056534150010718553432516105779074649621680548544720340491097273798868570137121041964553021815966930233258254959839805440 : Int) = (-295014037996378306159789982909699948918774072755739090578401279874390945410043948817794740335073450346992118140061904428308486802870277094950829778133480132565217 : Int) * 417146653042542089288063501283752158149735932165932134450634023505261960291573961636393589127312611310724394634609916535530956684799398155 * 7049745029839768712897048683068785897702280666322467560307930993548326698895193822546879336935949327525386490567714641872836271566290431082935670800662233350144 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082E2LogY) * q11EdgeS003G020082E2LogP6) / ((1 : Rat) - (q11EdgeS003G020082E2LogY ^ 2))))) = N3.frac (-295014037996378306159789982909699948918774072755739090578401279874390945410043948817794740335073450346992118140061904428308486802870277094950829778133480132565217) (2714151836488310954465363742981482570615378056534150010718553432516105779074649621680548544720340491097273798868570137121041964553021815966930233258254959839805440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2714151836488310954465363742981482570615378056534150010718553432516105779074649621680548544720340491097273798868570137121041964553021815966930233258254959839805440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (986266539233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2714151836488310954465363742981482570615378056534150010718553432516105779074649621680548544720340491097273798868570137121041964553021815966930233258254959839805440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-295014037996378306159789982909699948918774072755739090578401279874390945410043948817794740335073450346992118140061904428308486802870277094950829778133480132565217 : Int) * 986266539233 + (1 : Int) * 2714151836488310954465363742981482570615378056534150010718553432516105779074649621680548544720340491097273798868570137121041964553021815966930233258254959839805440) * (2714151836488310954465363742981482570615378056534150010718553432516105779074649621680548544720340491097273798868570137121041964553021815966930233258254959839805440 : Int) = (-295014037993626360586741288376279285119193959549330075743679355323497969193846835878225853362257881796050623592685897819886013902409638250601175769204905045645537 : Int) * 2714151836488310954465363742981482570615378056534150010718553432516105779074649621680548544720340491097273798868570137121041964553021815966930233258254959839805440 * 986266539233 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082E2LogY) * q11EdgeS003G020082E2LogP6) / ((1 : Rat) - (q11EdgeS003G020082E2LogY ^ 2))))) + ((q11EdgeS003G020082E2LogUp - q11EdgeS003G020082E2LogDown) / q11EdgeS003G020082E2LogDown)) = N3.frac (-295014037993626360586741288376279285119193959549330075743679355323497969193846835878225853362257881796050623592685897819886013902409638250601175769204905045645537) (2714151836488310954465363742981482570615378056534150010718553432516105779074649621680548544720340491097273798868570137121041964553021815966930233258254959839805440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G020082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2714151836488310954465363742981482570615378056534150010718553432516105779074649621680548544720340491097273798868570137121041964553021815966930233258254959839805440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (258841689728575797506843923853061921178376966145911217758040755511866166980233156364493231269868897542693500410897268020729252295782262417500518155885215744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-295014037993626360586741288376279285119193959549330075743679355323497969193846835878225853362257881796050623592685897819886013902409638250601175769204905045645537 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 2714151836488310954465363742981482570615378056534150010718553432516105779074649621680548544720340491097273798868570137121041964553021815966930233258254959839805440) * (258841689728575797506843923853061921178376966145911217758040755511866166980233156364493231269868897542693500410897268020729252295782262417500518155885215744000000000000000000000 : Int) = (-386965505994850847479116820986140780920794804458582326786579419988346534388942354582769115001661984891059087598998306510970133455162012436740989526416410476349395473791878863121 : Int) * 2714151836488310954465363742981482570615378056534150010718553432516105779074649621680548544720340491097273798868570137121041964553021815966930233258254959839805440 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082E2LogY) * q11EdgeS003G020082E2LogP6) / ((1 : Rat) - (q11EdgeS003G020082E2LogY ^ 2))))) + ((q11EdgeS003G020082E2LogUp - q11EdgeS003G020082E2LogDown) / q11EdgeS003G020082E2LogDown)) + ((q11EdgeS003G020082E2LogK : Rat) * L2.lo)) = N3.frac (-386965505994850847479116820986140780920794804458582326786579419988346534388942354582769115001661984891059087598998306510970133455162012436740989526416410476349395473791878863121) (258841689728575797506843923853061921178376966145911217758040755511866166980233156364493231269868897542693500410897268020729252295782262417500518155885215744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (258841689728575797506843923853061921178376966145911217758040755511866166980233156364493231269868897542693500410897268020729252295782262417500518155885215744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1643757904054 : Int) * 258841689728575797506843923853061921178376966145911217758040755511866166980233156364493231269868897542693500410897268020729252295782262417500518155885215744000000000000000000000 ≤ (-386965505995113330455922324758828953050749880890677031251362927627183391173263268233351904057598445566617248553429282303175852263160470377134949764416659539686306719759411013359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188988389133535478216110630059593061967918310042582411790486866596389048893780455030545721822877614205669571200285122077957033079389586683106422790152252315722933606624228540416 rfl
  have hInt115 : (-386965505995113330455922324758828953050749880890677031251362927627183391173263268233351904057598445566617248553429282303175852263160470377134949764416659539686306719759411013359 : Int) * 1099511627776 < ((-1643757904054 : Int)+1) * 258841689728575797506843923853061921178376966145911217758040755511866166980233156364493231269868897542693500410897268020729252295782262417500518155885215744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69853300595040319290733293793468859210458656103328805967553888915477118086452701333947509446991283337023929210612145942772219216392675734394095365732963428277066393375771459583 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082E2LogY) * q11EdgeS003G020082E2LogP6) / ((1 : Rat) - (q11EdgeS003G020082E2LogY ^ 2))))) + ((q11EdgeS003G020082E2LogK : Rat) * L2.hi))) = N3.frac (-1643757904054) 1099511627776 := root129_rdn_cert (-1643757904054 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (258841689728575797506843923853061921178376966145911217758040755511866166980233156364493231269868897542693500410897268020729252295782262417500518155885215744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1643757904052 : Int)-1) * 258841689728575797506843923853061921178376966145911217758040755511866166980233156364493231269868897542693500410897268020729252295782262417500518155885215744000000000000000000000 < (-386965505994850847479116820986140780920794804458582326786579419988346534388942354582769115001661984891059087598998306510970133455162012436740989526416410476349395473791878863121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218749784495869186373347936075514238396484179360440545448888829316599604625368184608788683964174885030384023913548874095750679324042928268280123357253642929524524160420994351103 rfl
  have hInt119 : (-386965505994850847479116820986140780920794804458582326786579419988346534388942354582769115001661984891059087598998306510970133455162012436740989526416410476349395473791878863121 : Int) * 1099511627776 ≤ (-1643757904052 : Int) * 258841689728575797506843923853061921178376966145911217758040755511866166980233156364493231269868897542693500410897268020729252295782262417500518155885215744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40091905232706611133495987777547682781892786785470672309151926195266562354864971755704547305694012512309476497348393924978572971739334149220394798631572814475475839579005648896 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082E2LogY) * q11EdgeS003G020082E2LogP6) / ((1 : Rat) - (q11EdgeS003G020082E2LogY ^ 2))))) + ((q11EdgeS003G020082E2LogUp - q11EdgeS003G020082E2LogDown) / q11EdgeS003G020082E2LogDown)) + ((q11EdgeS003G020082E2LogK : Rat) * L2.lo))) = N3.frac (-1643757904052) 1099511627776 := root129_rup_cert (-1643757904052 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G020082E2LogPositive.lo = N3.frac (-821878952027) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G020082E2LogPositive.hi = N3.frac (-410939476013) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1643757904054 : Int) * 549755813888 = (-821878952027 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082E2LogY) * q11EdgeS003G020082E2LogP6) / ((1 : Rat) - (q11EdgeS003G020082E2LogY ^ 2))))) + ((q11EdgeS003G020082E2LogK : Rat) * L2.hi))) = q11EdgeS003G020082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1643757904052 : Int) * 274877906944 = (-410939476013 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G020082E2LogY * q11EdgeS003G020082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082E2LogY) * q11EdgeS003G020082E2LogP6) / ((1 : Rat) - (q11EdgeS003G020082E2LogY ^ 2))))) + ((q11EdgeS003G020082E2LogUp - q11EdgeS003G020082E2LogDown) / q11EdgeS003G020082E2LogDown)) + ((q11EdgeS003G020082E2LogK : Rat) * L2.lo))) = q11EdgeS003G020082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G020082E2LogValue : QI := ⟨((-821878952027 : Rat) / 549755813888), ((-410939476013 : Rat) / 274877906944)⟩
theorem q11EdgeS003G020082E2LogValue_exact : logI q11EdgeS003G020082E2LogArgument = q11EdgeS003G020082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G020082E2LogArgument q11EdgeS003G020082E2LogK q11EdgeS003G020082E2LogPositive q11EdgeS003G020082E2LogValue q11EdgeS003G020082E2LogK_exact q11EdgeS003G020082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082E2LogArgument = N3.frac (363742944547174396586368028164585336159361) (1622034535864611819557033574258384025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1622034535864611819557033574258384025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1622034535864611819557033574258384024999999 rfl
  have hInt7 : (0 : Int) * 1622034535864611819557033574258384025000000 < (363742944547174396586368028164585336159361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363742944547174396586368028164585336159360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G020082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082E2LogPositive.lo = N3.frac (-821878952027) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G020082E2LogPositive.hi = N3.frac (-410939476013) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G020082E2LogValue.lo = N3.frac (-821878952027) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G020082E2LogValue.hi = N3.frac (-410939476013) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-821878952027 : Int) * 549755813888 = (-821878952027 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G020082E2LogPositive.lo = q11EdgeS003G020082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-410939476013 : Int) * 274877906944 = (-410939476013 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G020082E2LogPositive.hi = q11EdgeS003G020082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G020082E2AtanMagnitude : Rat := ((457274209233100936769 : Rat) / 393247049725000000000)
def q11EdgeS003G020082E2AtanReduced : Rat := ((393247049725000000000 : Rat) / 457274209233100936769)
def q11EdgeS003G020082E2AtanRatio : Rat := ((201165571200697189693 : Rat) / 3008837986107403747076)
def q11EdgeS003G020082E2AtanDown : Rat := ((73511397311 : Rat) / 1099511627776)
def q11EdgeS003G020082E2AtanUp : Rat := ((1148615583 : Rat) / 17179869184)
def q11EdgeS003G020082E2AtanIndex : Nat := 3
theorem q11EdgeS003G020082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G020082E2AtanArgument = q11EdgeS003G020082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G020082E2AtanArgument = N3.frac (457274209233100936769) (393247049725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (0 : Int) * 393247049725000000000 ≤ (457274209233100936769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 457274209233100936769 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G020082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G020082E2AtanMagnitude = N3.frac (457274209233100936769) (393247049725000000000) := rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (457274209233100936769 : Int) * 393247049725000000000 = (457274209233100936769 : Int) * 393247049725000000000 := rfl
  have hBridge11 : q11EdgeS003G020082E2AtanArgument = q11EdgeS003G020082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G020082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G020082E2AtanMagnitude = q11EdgeS003G020082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G020082E2AtanMagnitude = N3.frac (457274209233100936769) (393247049725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (1 : Int) * 393247049725000000000 < (457274209233100936769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64027159508100936768 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G020082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (457274209233100936769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (457274209233100936769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 393247049725000000000 * (457274209233100936769 : Int) = (393247049725000000000 : Int) * 1 * (457274209233100936769 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G020082E2AtanMagnitude) = N3.frac (393247049725000000000) (457274209233100936769) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G020082E2AtanReduced = N3.frac (393247049725000000000) (457274209233100936769) := rfl
  have hInt14 : (457274209233100936769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (457274209233100936769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (393247049725000000000 : Int) * 457274209233100936769 = (393247049725000000000 : Int) * 457274209233100936769 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G020082E2AtanMagnitude) = q11EdgeS003G020082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G020082E2AtanIndex_exact : atIdx q11EdgeS003G020082E2AtanReduced = q11EdgeS003G020082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G020082E2AtanReduced = N3.frac (393247049725000000000) (457274209233100936769) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (457274209233100936769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 457274209233100936768 rfl
  have hInt12 : (1 : Int) * 457274209233100936769 ≤ (393247049725000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2688702188566899063231 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G020082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (457274209233100936769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 457274209233100936768 rfl
  have hInt24 : (3 : Int) * 457274209233100936769 ≤ (393247049725000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1774153770100697189693 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G020082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (457274209233100936769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 457274209233100936768 rfl
  have hInt36 : (5 : Int) * 457274209233100936769 ≤ (393247049725000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 859605351634495316155 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS003G020082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS003G020082E2AtanIndex]
theorem q11EdgeS003G020082E2AtanRatio_exact : (q11EdgeS003G020082E2AtanReduced - (q11EdgeS003G020082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G020082E2AtanReduced * ((q11EdgeS003G020082E2AtanIndex : Rat) / 4)) = q11EdgeS003G020082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G020082E2AtanReduced = N3.frac (393247049725000000000) (457274209233100936769) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS003G020082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS003G020082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G020082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G020082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (457274209233100936769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1829096836932403747076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((393247049725000000000 : Int) * 4 - (3 : Int) * 457274209233100936769) * (1829096836932403747076 : Int) = (201165571200697189693 : Int) * 457274209233100936769 * 4 := rfl
  have hBridge16 : (q11EdgeS003G020082E2AtanReduced - ((q11EdgeS003G020082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (201165571200697189693) (1829096836932403747076) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (457274209233100936769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (457274209233100936769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (393247049725000000000 : Int) * (3 : Int) * (457274209233100936769 : Int) = (294935287293750000000 : Int) * 457274209233100936769 * 4 := rfl
  have hBridge22 : (q11EdgeS003G020082E2AtanReduced * ((q11EdgeS003G020082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (294935287293750000000) (457274209233100936769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (457274209233100936769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (457274209233100936769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 457274209233100936769 + (294935287293750000000 : Int) * 1) * (457274209233100936769 : Int) = (752209496526850936769 : Int) * 1 * 457274209233100936769 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G020082E2AtanReduced * ((q11EdgeS003G020082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (752209496526850936769) (457274209233100936769) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1829096836932403747076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (457274209233100936769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3008837986107403747076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (752209496526850936769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (201165571200697189693 : Int) * 457274209233100936769 * (3008837986107403747076 : Int) = (201165571200697189693 : Int) * 1829096836932403747076 * (752209496526850936769 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082E2AtanReduced - ((q11EdgeS003G020082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082E2AtanReduced * ((q11EdgeS003G020082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (201165571200697189693) (3008837986107403747076) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G020082E2AtanRatio = N3.frac (201165571200697189693) (3008837986107403747076) := rfl
  have hInt35 : (3008837986107403747076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3008837986107403747076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (201165571200697189693 : Int) * 3008837986107403747076 = (201165571200697189693 : Int) * 3008837986107403747076 := rfl
  have hBridge38 : ((q11EdgeS003G020082E2AtanReduced - ((q11EdgeS003G020082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082E2AtanReduced * ((q11EdgeS003G020082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G020082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G020082E2AtanDown_exact : rdn q11EdgeS003G020082E2AtanRatio = q11EdgeS003G020082E2AtanDown := by
  have hBridge1 : q11EdgeS003G020082E2AtanRatio = N3.frac (201165571200697189693) (3008837986107403747076) := rfl
  have hInt2 : 0 < (3008837986107403747076 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (73511397311 : Int) * 3008837986107403747076 ≤ (201165571200697189693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2196938655425089200132 rfl
  have hInt4 : (201165571200697189693 : Int) * 1099511627776 < ((73511397311 : Int)+1) * 3008837986107403747076 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 811899330682314546943 rfl
  have hBridge5 : (rdn q11EdgeS003G020082E2AtanRatio) = N3.frac (73511397311) 1099511627776 := root129_rdn_cert (73511397311 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082E2AtanDown = N3.frac (73511397311) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73511397311 : Int) * 1099511627776 = (73511397311 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G020082E2AtanRatio) = q11EdgeS003G020082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G020082E2AtanUp_exact : rup q11EdgeS003G020082E2AtanRatio = q11EdgeS003G020082E2AtanUp := by
  have hBridge1 : q11EdgeS003G020082E2AtanRatio = N3.frac (201165571200697189693) (3008837986107403747076) := rfl
  have hInt2 : 0 < (3008837986107403747076 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((73511397312 : Int)-1) * 3008837986107403747076 < (201165571200697189693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2196938655425089200131 rfl
  have hInt4 : (201165571200697189693 : Int) * 1099511627776 ≤ (73511397312 : Int) * 3008837986107403747076 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 811899330682314546944 rfl
  have hBridge5 : (rup q11EdgeS003G020082E2AtanRatio) = N3.frac (73511397312) 1099511627776 := root129_rup_cert (73511397312 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082E2AtanUp = N3.frac (1148615583) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73511397312 : Int) * 17179869184 = (1148615583 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G020082E2AtanRatio) = q11EdgeS003G020082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G020082E2AtanH0 : Rat := ((812199966752026133307490315359690522715103121653720107472230516315655233063104500215381484149668339930472632229412502799343 : Rat) / (315 * 2 ^ 400))
def q11EdgeS003G020082E2AtanH1 : Rat := ((223679034362569677325537843248847337396290294087764325544923127038264244827709627762304969213703057 : Rat) / (315 * 2 ^ 320))
def q11EdgeS003G020082E2AtanH2 : Rat := ((110957193115452948919914154300356295074471922813547664367377674612154062063 : Rat) / (315 * 2 ^ 240))
def q11EdgeS003G020082E2AtanH3 : Rat := ((13107951370408767168842770754372943598368960231965 : Rat) / (63 * 2 ^ 160))
def q11EdgeS003G020082E2AtanH4 : Rat := ((1204504425995398149044677 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G020082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082E2AtanP1 : Rat := ((5403925534615698030721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G020082E2AtanP2 : Rat := ((29202411183671557775272540725061717459779841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G020082E2AtanP3 : Rat := ((157807655467789761989443001385909567900284673729532644625914495361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G020082E2AtanP4 : Rat := ((852780818940225672062749878130259456936235308949477776691098471457891126291496189985281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G020082E2AtanP5 : Rat := ((4608364042901571799840343121183861103287478889020888657214237554809730787565551780458469992047665993675817601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G020082E2AtanP6 : Rat := ((24903256124240635963951531031884010166686460450327223605198013684858240786891248512970962841525194512956653735041084471015290520321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G020082E2AtanH6_exact : hsum (-q11EdgeS003G020082E2AtanDown ^ 2) 6 0 = q11EdgeS003G020082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G020082E2AtanDown = N3.frac (73511397311) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73511397311 : Int) * (73511397311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5403925534615698030721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E2AtanDown ^ 2) = (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) := pow_two q11EdgeS003G020082E2AtanDown
  have hBridge8 : (q11EdgeS003G020082E2AtanDown ^ 2) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082E2AtanDown ^ 2)) = N3.frac (-5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G020082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G020082E2AtanH5_exact : hsum (-q11EdgeS003G020082E2AtanDown ^ 2) 5 1 = q11EdgeS003G020082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G020082E2AtanDown = N3.frac (73511397311) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73511397311 : Int) * (73511397311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5403925534615698030721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E2AtanDown ^ 2) = (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) := pow_two q11EdgeS003G020082E2AtanDown
  have hBridge8 : (q11EdgeS003G020082E2AtanDown ^ 2) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082E2AtanDown ^ 2)) = N3.frac (-5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5403925534615698030721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082E2AtanDown ^ 2)) * q11EdgeS003G020082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082E2AtanDown ^ 2)) * q11EdgeS003G020082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082E2AtanDown ^ 2)) * q11EdgeS003G020082E2AtanH6)) = q11EdgeS003G020082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082E2AtanDown ^ 2) 5 0 q11EdgeS003G020082E2AtanH6 q11EdgeS003G020082E2AtanH5 q11EdgeS003G020082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e2e024557b2de51c : q11EdgeS003G020082E2AtanH4 = N3.frac (1204504425995398149044677) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G020082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E2AtanH4_exact : hsum (-q11EdgeS003G020082E2AtanDown ^ 2) 4 2 = q11EdgeS003G020082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G020082E2AtanDown = N3.frac (73511397311) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73511397311 : Int) * (73511397311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5403925534615698030721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E2AtanDown ^ 2) = (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) := pow_two q11EdgeS003G020082E2AtanDown
  have hBridge8 : (q11EdgeS003G020082E2AtanDown ^ 2) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082E2AtanDown ^ 2)) = N3.frac (-5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082E2AtanH4 = N3.frac (1204504425995398149044677) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e2e024557b2de51c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-5403925534615698030721 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-491265957692336184611 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082E2AtanDown ^ 2)) * q11EdgeS003G020082E2AtanH5) = N3.frac (-491265957692336184611) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-491265957692336184611 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1204504425995398149044677 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082E2AtanDown ^ 2)) * q11EdgeS003G020082E2AtanH5)) = N3.frac (1204504425995398149044677) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1204504425995398149044677 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1204504425995398149044677 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082E2AtanDown ^ 2)) * q11EdgeS003G020082E2AtanH5)) = q11EdgeS003G020082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082E2AtanDown ^ 2) 4 1 q11EdgeS003G020082E2AtanH5 q11EdgeS003G020082E2AtanH4 q11EdgeS003G020082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_58c5a96d1b81f3ab : q11EdgeS003G020082E2AtanH3 = N3.frac (13107951370408767168842770754372943598368960231965) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G020082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E2AtanH3_exact : hsum (-q11EdgeS003G020082E2AtanDown ^ 2) 3 3 = q11EdgeS003G020082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G020082E2AtanDown = N3.frac (73511397311) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73511397311 : Int) * (73511397311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5403925534615698030721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E2AtanDown ^ 2) = (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) := pow_two q11EdgeS003G020082E2AtanDown
  have hBridge8 : (q11EdgeS003G020082E2AtanDown ^ 2) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082E2AtanDown ^ 2)) = N3.frac (-5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082E2AtanH3 = N3.frac (13107951370408767168842770754372943598368960231965) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58c5a96d1b81f3ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082E2AtanH4 = N3.frac (1204504425995398149044677) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e2e024557b2de51c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-5403925534615698030721 : Int) * (1204504425995398149044677 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-6509052224194156427198962867657654076347522117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082E2AtanDown ^ 2)) * q11EdgeS003G020082E2AtanH4) = N3.frac (-6509052224194156427198962867657654076347522117) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-6509052224194156427198962867657654076347522117 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13107951370408767168842770754372943598368960231965 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082E2AtanDown ^ 2)) * q11EdgeS003G020082E2AtanH4)) = N3.frac (13107951370408767168842770754372943598368960231965) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13107951370408767168842770754372943598368960231965 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13107951370408767168842770754372943598368960231965 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082E2AtanDown ^ 2)) * q11EdgeS003G020082E2AtanH4)) = q11EdgeS003G020082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082E2AtanDown ^ 2) 3 2 q11EdgeS003G020082E2AtanH4 q11EdgeS003G020082E2AtanH3 q11EdgeS003G020082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1db3fc57c81f8b5b : q11EdgeS003G020082E2AtanH2 = N3.frac (110957193115452948919914154300356295074471922813547664367377674612154062063) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G020082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E2AtanH2_exact : hsum (-q11EdgeS003G020082E2AtanDown ^ 2) 2 4 = q11EdgeS003G020082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G020082E2AtanDown = N3.frac (73511397311) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73511397311 : Int) * (73511397311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5403925534615698030721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E2AtanDown ^ 2) = (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) := pow_two q11EdgeS003G020082E2AtanDown
  have hBridge8 : (q11EdgeS003G020082E2AtanDown ^ 2) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082E2AtanDown ^ 2)) = N3.frac (-5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082E2AtanH2 = N3.frac (110957193115452948919914154300356295074471922813547664367377674612154062063) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1db3fc57c81f8b5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082E2AtanH3 = N3.frac (13107951370408767168842770754372943598368960231965) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58c5a96d1b81f3ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-5403925534615698030721 : Int) * (13107951370408767168842770754372943598368960231965 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-70834393117052768766717649289514284531912537923265998856703213856196765 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082E2AtanDown ^ 2)) * q11EdgeS003G020082E2AtanH3) = N3.frac (-70834393117052768766717649289514284531912537923265998856703213856196765) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-70834393117052768766717649289514284531912537923265998856703213856196765 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110957193115452948919914154300356295074471922813547664367377674612154062063 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082E2AtanDown ^ 2)) * q11EdgeS003G020082E2AtanH3)) = N3.frac (110957193115452948919914154300356295074471922813547664367377674612154062063) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110957193115452948919914154300356295074471922813547664367377674612154062063 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110957193115452948919914154300356295074471922813547664367377674612154062063 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082E2AtanDown ^ 2)) * q11EdgeS003G020082E2AtanH3)) = q11EdgeS003G020082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082E2AtanDown ^ 2) 2 3 q11EdgeS003G020082E2AtanH3 q11EdgeS003G020082E2AtanH2 q11EdgeS003G020082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e91328a9da1644dd : q11EdgeS003G020082E2AtanH1 = N3.frac (223679034362569677325537843248847337396290294087764325544923127038264244827709627762304969213703057) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G020082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E2AtanH1_exact : hsum (-q11EdgeS003G020082E2AtanDown ^ 2) 1 5 = q11EdgeS003G020082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G020082E2AtanDown = N3.frac (73511397311) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73511397311 : Int) * (73511397311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5403925534615698030721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E2AtanDown ^ 2) = (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) := pow_two q11EdgeS003G020082E2AtanDown
  have hBridge8 : (q11EdgeS003G020082E2AtanDown ^ 2) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082E2AtanDown ^ 2)) = N3.frac (-5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082E2AtanH1 = N3.frac (223679034362569677325537843248847337396290294087764325544923127038264244827709627762304969213703057) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e91328a9da1644dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082E2AtanH2 = N3.frac (110957193115452948919914154300356295074471922813547664367377674612154062063) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1db3fc57c81f8b5b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-5403925534615698030721 : Int) * (110957193115452948919914154300356295074471922813547664367377674612154062063 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-599604409125881325939435898955634636993680759684215299516241783068826379257629990106049914637423 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082E2AtanDown ^ 2)) * q11EdgeS003G020082E2AtanH2) = N3.frac (-599604409125881325939435898955634636993680759684215299516241783068826379257629990106049914637423) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-599604409125881325939435898955634636993680759684215299516241783068826379257629990106049914637423 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223679034362569677325537843248847337396290294087764325544923127038264244827709627762304969213703057 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082E2AtanDown ^ 2)) * q11EdgeS003G020082E2AtanH2)) = N3.frac (223679034362569677325537843248847337396290294087764325544923127038264244827709627762304969213703057) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223679034362569677325537843248847337396290294087764325544923127038264244827709627762304969213703057 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223679034362569677325537843248847337396290294087764325544923127038264244827709627762304969213703057 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082E2AtanDown ^ 2)) * q11EdgeS003G020082E2AtanH2)) = q11EdgeS003G020082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082E2AtanDown ^ 2) 1 4 q11EdgeS003G020082E2AtanH2 q11EdgeS003G020082E2AtanH1 q11EdgeS003G020082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0901132ecfa893cd : q11EdgeS003G020082E2AtanH0 = N3.frac (812199966752026133307490315359690522715103121653720107472230516315655233063104500215381484149668339930472632229412502799343) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G020082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E2AtanH0_exact : hsum (-q11EdgeS003G020082E2AtanDown ^ 2) 0 6 = q11EdgeS003G020082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G020082E2AtanDown = N3.frac (73511397311) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73511397311 : Int) * (73511397311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5403925534615698030721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E2AtanDown ^ 2) = (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) := pow_two q11EdgeS003G020082E2AtanDown
  have hBridge8 : (q11EdgeS003G020082E2AtanDown ^ 2) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082E2AtanDown ^ 2)) = N3.frac (-5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082E2AtanH0 = N3.frac (812199966752026133307490315359690522715103121653720107472230516315655233063104500215381484149668339930472632229412502799343) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0901132ecfa893cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082E2AtanH1 = N3.frac (223679034362569677325537843248847337396290294087764325544923127038264244827709627762304969213703057) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e91328a9da1644dd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-5403925534615698030721 : Int) * (223679034362569677325537843248847337396290294087764325544923127038264244827709627762304969213703057 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-1208744845350072434124223821258217698754203087485299069427180994648767872200476092956802133575076971836866942002957614097 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082E2AtanDown ^ 2)) * q11EdgeS003G020082E2AtanH1) = N3.frac (-1208744845350072434124223821258217698754203087485299069427180994648767872200476092956802133575076971836866942002957614097) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-1208744845350072434124223821258217698754203087485299069427180994648767872200476092956802133575076971836866942002957614097 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (812199966752026133307490315359690522715103121653720107472230516315655233063104500215381484149668339930472632229412502799343 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082E2AtanDown ^ 2)) * q11EdgeS003G020082E2AtanH1)) = N3.frac (812199966752026133307490315359690522715103121653720107472230516315655233063104500215381484149668339930472632229412502799343) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (812199966752026133307490315359690522715103121653720107472230516315655233063104500215381484149668339930472632229412502799343 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (812199966752026133307490315359690522715103121653720107472230516315655233063104500215381484149668339930472632229412502799343 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082E2AtanDown ^ 2)) * q11EdgeS003G020082E2AtanH1)) = q11EdgeS003G020082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082E2AtanDown ^ 2) 0 5 q11EdgeS003G020082E2AtanH1 q11EdgeS003G020082E2AtanH0 q11EdgeS003G020082E2AtanH1_exact hBridge33
theorem q11EdgeS003G020082E2AtanP0_exact : (q11EdgeS003G020082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G020082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G020082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_78f941999007e240 : q11EdgeS003G020082E2AtanP1 = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G020082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E2AtanP1_exact : (q11EdgeS003G020082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G020082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G020082E2AtanP1 = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_78f941999007e240
  have hBridge2 : q11EdgeS003G020082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082E2AtanDown = N3.frac (73511397311) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73511397311 : Int) * (73511397311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5403925534615698030721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E2AtanDown ^ 2) = (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) := pow_two q11EdgeS003G020082E2AtanDown
  have hBridge10 : (q11EdgeS003G020082E2AtanDown ^ 2) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5403925534615698030721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5403925534615698030721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082E2AtanP0 * (q11EdgeS003G020082E2AtanDown ^ 2)) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5403925534615698030721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5403925534615698030721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082E2AtanP0 * (q11EdgeS003G020082E2AtanDown ^ 2)) = q11EdgeS003G020082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E2AtanDown ^ 2) 0 q11EdgeS003G020082E2AtanP0 q11EdgeS003G020082E2AtanP1 q11EdgeS003G020082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3a2b25e33e181efa : q11EdgeS003G020082E2AtanP2 = N3.frac (29202411183671557775272540725061717459779841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G020082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E2AtanP2_exact : (q11EdgeS003G020082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G020082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G020082E2AtanP2 = N3.frac (29202411183671557775272540725061717459779841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3a2b25e33e181efa
  have hBridge2 : q11EdgeS003G020082E2AtanP1 = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_78f941999007e240
  have hBridge3 : q11EdgeS003G020082E2AtanDown = N3.frac (73511397311) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73511397311 : Int) * (73511397311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5403925534615698030721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E2AtanDown ^ 2) = (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) := pow_two q11EdgeS003G020082E2AtanDown
  have hBridge10 : (q11EdgeS003G020082E2AtanDown ^ 2) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5403925534615698030721 : Int) * (5403925534615698030721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (29202411183671557775272540725061717459779841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082E2AtanP1 * (q11EdgeS003G020082E2AtanDown ^ 2)) = N3.frac (29202411183671557775272540725061717459779841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29202411183671557775272540725061717459779841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (29202411183671557775272540725061717459779841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082E2AtanP1 * (q11EdgeS003G020082E2AtanDown ^ 2)) = q11EdgeS003G020082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E2AtanDown ^ 2) 1 q11EdgeS003G020082E2AtanP1 q11EdgeS003G020082E2AtanP2 q11EdgeS003G020082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6f59f41b2adefe24 : q11EdgeS003G020082E2AtanP3 = N3.frac (157807655467789761989443001385909567900284673729532644625914495361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G020082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E2AtanP3_exact : (q11EdgeS003G020082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G020082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G020082E2AtanP3 = N3.frac (157807655467789761989443001385909567900284673729532644625914495361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f59f41b2adefe24
  have hBridge2 : q11EdgeS003G020082E2AtanP2 = N3.frac (29202411183671557775272540725061717459779841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3a2b25e33e181efa
  have hBridge3 : q11EdgeS003G020082E2AtanDown = N3.frac (73511397311) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73511397311 : Int) * (73511397311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5403925534615698030721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E2AtanDown ^ 2) = (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) := pow_two q11EdgeS003G020082E2AtanDown
  have hBridge10 : (q11EdgeS003G020082E2AtanDown ^ 2) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29202411183671557775272540725061717459779841 : Int) * (5403925534615698030721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (157807655467789761989443001385909567900284673729532644625914495361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082E2AtanP2 * (q11EdgeS003G020082E2AtanDown ^ 2)) = N3.frac (157807655467789761989443001385909567900284673729532644625914495361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (157807655467789761989443001385909567900284673729532644625914495361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (157807655467789761989443001385909567900284673729532644625914495361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082E2AtanP2 * (q11EdgeS003G020082E2AtanDown ^ 2)) = q11EdgeS003G020082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E2AtanDown ^ 2) 2 q11EdgeS003G020082E2AtanP2 q11EdgeS003G020082E2AtanP3 q11EdgeS003G020082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_61f0bcd5bd8da5c3 : q11EdgeS003G020082E2AtanP4 = N3.frac (852780818940225672062749878130259456936235308949477776691098471457891126291496189985281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G020082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E2AtanP4_exact : (q11EdgeS003G020082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G020082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G020082E2AtanP4 = N3.frac (852780818940225672062749878130259456936235308949477776691098471457891126291496189985281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_61f0bcd5bd8da5c3
  have hBridge2 : q11EdgeS003G020082E2AtanP3 = N3.frac (157807655467789761989443001385909567900284673729532644625914495361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f59f41b2adefe24
  have hBridge3 : q11EdgeS003G020082E2AtanDown = N3.frac (73511397311) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73511397311 : Int) * (73511397311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5403925534615698030721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E2AtanDown ^ 2) = (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) := pow_two q11EdgeS003G020082E2AtanDown
  have hBridge10 : (q11EdgeS003G020082E2AtanDown ^ 2) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (157807655467789761989443001385909567900284673729532644625914495361 : Int) * (5403925534615698030721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (852780818940225672062749878130259456936235308949477776691098471457891126291496189985281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082E2AtanP3 * (q11EdgeS003G020082E2AtanDown ^ 2)) = N3.frac (852780818940225672062749878130259456936235308949477776691098471457891126291496189985281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (852780818940225672062749878130259456936235308949477776691098471457891126291496189985281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (852780818940225672062749878130259456936235308949477776691098471457891126291496189985281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082E2AtanP3 * (q11EdgeS003G020082E2AtanDown ^ 2)) = q11EdgeS003G020082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E2AtanDown ^ 2) 3 q11EdgeS003G020082E2AtanP3 q11EdgeS003G020082E2AtanP4 q11EdgeS003G020082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e431df5bd5d1c24a : q11EdgeS003G020082E2AtanP5 = N3.frac (4608364042901571799840343121183861103287478889020888657214237554809730787565551780458469992047665993675817601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G020082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E2AtanP5_exact : (q11EdgeS003G020082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G020082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G020082E2AtanP5 = N3.frac (4608364042901571799840343121183861103287478889020888657214237554809730787565551780458469992047665993675817601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e431df5bd5d1c24a
  have hBridge2 : q11EdgeS003G020082E2AtanP4 = N3.frac (852780818940225672062749878130259456936235308949477776691098471457891126291496189985281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_61f0bcd5bd8da5c3
  have hBridge3 : q11EdgeS003G020082E2AtanDown = N3.frac (73511397311) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73511397311 : Int) * (73511397311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5403925534615698030721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E2AtanDown ^ 2) = (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) := pow_two q11EdgeS003G020082E2AtanDown
  have hBridge10 : (q11EdgeS003G020082E2AtanDown ^ 2) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (852780818940225672062749878130259456936235308949477776691098471457891126291496189985281 : Int) * (5403925534615698030721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4608364042901571799840343121183861103287478889020888657214237554809730787565551780458469992047665993675817601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082E2AtanP4 * (q11EdgeS003G020082E2AtanDown ^ 2)) = N3.frac (4608364042901571799840343121183861103287478889020888657214237554809730787565551780458469992047665993675817601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4608364042901571799840343121183861103287478889020888657214237554809730787565551780458469992047665993675817601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4608364042901571799840343121183861103287478889020888657214237554809730787565551780458469992047665993675817601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082E2AtanP4 * (q11EdgeS003G020082E2AtanDown ^ 2)) = q11EdgeS003G020082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E2AtanDown ^ 2) 4 q11EdgeS003G020082E2AtanP4 q11EdgeS003G020082E2AtanP5 q11EdgeS003G020082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9de5e1d6d15813eb : q11EdgeS003G020082E2AtanP6 = N3.frac (24903256124240635963951531031884010166686460450327223605198013684858240786891248512970962841525194512956653735041084471015290520321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G020082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E2AtanP6_exact : (q11EdgeS003G020082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G020082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G020082E2AtanP6 = N3.frac (24903256124240635963951531031884010166686460450327223605198013684858240786891248512970962841525194512956653735041084471015290520321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9de5e1d6d15813eb
  have hBridge2 : q11EdgeS003G020082E2AtanP5 = N3.frac (4608364042901571799840343121183861103287478889020888657214237554809730787565551780458469992047665993675817601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e431df5bd5d1c24a
  have hBridge3 : q11EdgeS003G020082E2AtanDown = N3.frac (73511397311) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73511397311 : Int) * (73511397311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5403925534615698030721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E2AtanDown ^ 2) = (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanDown) := pow_two q11EdgeS003G020082E2AtanDown
  have hBridge10 : (q11EdgeS003G020082E2AtanDown ^ 2) = N3.frac (5403925534615698030721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4608364042901571799840343121183861103287478889020888657214237554809730787565551780458469992047665993675817601 : Int) * (5403925534615698030721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (24903256124240635963951531031884010166686460450327223605198013684858240786891248512970962841525194512956653735041084471015290520321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082E2AtanP5 * (q11EdgeS003G020082E2AtanDown ^ 2)) = N3.frac (24903256124240635963951531031884010166686460450327223605198013684858240786891248512970962841525194512956653735041084471015290520321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24903256124240635963951531031884010166686460450327223605198013684858240786891248512970962841525194512956653735041084471015290520321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (24903256124240635963951531031884010166686460450327223605198013684858240786891248512970962841525194512956653735041084471015290520321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082E2AtanP5 * (q11EdgeS003G020082E2AtanDown ^ 2)) = q11EdgeS003G020082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E2AtanDown ^ 2) 5 q11EdgeS003G020082E2AtanP5 q11EdgeS003G020082E2AtanP6 q11EdgeS003G020082E2AtanP5_exact hBridge19
def q11EdgeS003G020082E2AtanSeries : QI := ⟨((938340908981109454199194657648784094335312870280961322304740311286652316186395438773331086305385209385746652210995779475271794596498017493454008117373090040059 : Rat) / (4095 * 2 ^ 520)), ((938340908993894167836826476424133900925892762192908377387543600973704636722924289890246441050523353961015115065840197621851278441343454937750240753341010114309 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS003G020082E2AtanShifted : QI := ⟨((952070446384833642146167654174538756536622120654163862910421484083939507468647361873177533589443952797007323708444818472529017466109445629496442945415570341766918443661265419 : Rat) / (390529632568359375 * 2 ^ 520)), ((952070446386052887451389926283042787716241464774005076870607723180017973727865960720528393652343050749086086117569073304596077750001075277812563084194003178533757025025521141 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS003G020082E2AtanPositive : QI := ⟨((1153508915292174106182516312613811617459161518310715519301008851972038131198016007698435783411283072113339079882235753459970214564520024304651416186589173561783053859715025419 : Rat) / (390529632568359375 * 2 ^ 520)), ((1153508915293393351494440851991982999117632868334811242525358665657389772613701645621963477422320741216541337805397297053803715334162833198358908658145306740826582601318528501 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS003G020082E2AtanValue : QI := ⟨((29567803655 : Rat) / 34359738368), ((473084858481 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7ef08edf73ea1c77 : q11EdgeS003G020082E2AtanSeries.lo = N3.frac (938340908981109454199194657648784094335312870280961322304740311286652316186395438773331086305385209385746652210995779475271794596498017493454008117373090040059) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a1b5f6512072a07 : q11EdgeS003G020082E2AtanSeries.hi = N3.frac (938340908993894167836826476424133900925892762192908377387543600973704636722924289890246441050523353961015115065840197621851278441343454937750240753341010114309) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E2AtanSeries_exact : atser q11EdgeS003G020082E2AtanRatio = q11EdgeS003G020082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G020082E2AtanRatio q11EdgeS003G020082E2AtanDown q11EdgeS003G020082E2AtanUp q11EdgeS003G020082E2AtanH0 q11EdgeS003G020082E2AtanP6 q11EdgeS003G020082E2AtanSeries
    q11EdgeS003G020082E2AtanDown_exact q11EdgeS003G020082E2AtanUp_exact q11EdgeS003G020082E2AtanH0_exact q11EdgeS003G020082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082E2AtanDown = N3.frac (73511397311) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G020082E2AtanUp = N3.frac (1148615583) (17179869184) := rfl
  have hBridge6 : q11EdgeS003G020082E2AtanH0 = N3.frac (812199966752026133307490315359690522715103121653720107472230516315655233063104500215381484149668339930472632229412502799343) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0901132ecfa893cd
  have hBridge7 : q11EdgeS003G020082E2AtanP6 = N3.frac (24903256124240635963951531031884010166686460450327223605198013684858240786891248512970962841525194512956653735041084471015290520321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9de5e1d6d15813eb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (73511397311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73511397311 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G020082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (73511397311 : Int) * (812199966752026133307490315359690522715103121653720107472230516315655233063104500215381484149668339930472632229412502799343 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (59705954451889183299821971104690895889311216036222986181580757384258799726998178450444993354759118325506779783828326193393402982766673 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanH0) = N3.frac (59705954451889183299821971104690895889311216036222986181580757384258799726998178450444993354759118325506779783828326193393402982766673) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (73511397311 : Int) * (24903256124240635963951531031884010166686460450327223605198013684858240786891248512970962841525194512956653735041084471015290520321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1830673155286647368517356471231571280231251730528292514401248988815629283197667849985846386449576103058513710037657283457117284995408950256831 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanP6) = N3.frac (1830673155286647368517356471231571280231251730528292514401248988815629283197667849985846386449576103058513710037657283457117284995408950256831) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1830673155286647368517356471231571280231251730528292514401248988815629283197667849985846386449576103058513710037657283457117284995408950256831 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1830673155286647368517356471231571280231251730528292514401248988815629283197667849985846386449576103058513710037657283457117284995408950256831 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanP6) / (13 : Rat)) = N3.frac (1830673155286647368517356471231571280231251730528292514401248988815629283197667849985846386449576103058513710037657283457117284995408950256831) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((59705954451889183299821971104690895889311216036222986181580757384258799726998178450444993354759118325506779783828326193393402982766673 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1830673155286647368517356471231571280231251730528292514401248988815629283197667849985846386449576103058513710037657283457117284995408950256831 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (938340908981109454199194657648784094335312870280961322304740311286652316186395438773331086305385209385746652210995779475271794596498017493454008117373090040059 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanH0) - ((q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanP6) / (13 : Rat))) = N3.frac (938340908981109454199194657648784094335312870280961322304740311286652316186395438773331086305385209385746652210995779475271794596498017493454008117373090040059) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((59705954451889183299821971104690895889311216036222986181580757384258799726998178450444993354759118325506779783828326193393402982766673 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1830673155286647368517356471231571280231251730528292514401248988815629283197667849985846386449576103058513710037657283457117284995408950256831 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (938340908981110607523282488236626260269889746170867867993330544110936388973258392619779500836130700468970115443940706338909118320586595477343555225011751843589 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanH0) + ((q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanP6) / (13 : Rat))) = N3.frac (938340908981110607523282488236626260269889746170867867993330544110936388973258392619779500836130700468970115443940706338909118320586595477343555225011751843589) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1148615583 : Int) * 1099511627776 - (73511397311 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G020082E2AtanUp - q11EdgeS003G020082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((938340908981110607523282488236626260269889746170867867993330544110936388973258392619779500836130700468970115443940706338909118320586595477343555225011751843589 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (938340908993894167836826476424133900925892762192908377387543600973704636722924289890246441050523353961015115065840197621851278441343454937750240753341010114309 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanH0) + ((q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G020082E2AtanUp - q11EdgeS003G020082E2AtanDown)) = N3.frac (938340908993894167836826476424133900925892762192908377387543600973704636722924289890246441050523353961015115065840197621851278441343454937750240753341010114309) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G020082E2AtanSeries.lo = N3.frac (938340908981109454199194657648784094335312870280961322304740311286652316186395438773331086305385209385746652210995779475271794596498017493454008117373090040059) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ef08edf73ea1c77
  have hBridge52 : q11EdgeS003G020082E2AtanSeries.hi = N3.frac (938340908993894167836826476424133900925892762192908377387543600973704636722924289890246441050523353961015115065840197621851278441343454937750240753341010114309) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a1b5f6512072a07
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (938340908981109454199194657648784094335312870280961322304740311286652316186395438773331086305385209385746652210995779475271794596498017493454008117373090040059 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (938340908981109454199194657648784094335312870280961322304740311286652316186395438773331086305385209385746652210995779475271794596498017493454008117373090040059 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanH0) - ((q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanP6) / (13 : Rat))) = q11EdgeS003G020082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (938340908993894167836826476424133900925892762192908377387543600973704636722924289890246441050523353961015115065840197621851278441343454937750240753341010114309 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (938340908993894167836826476424133900925892762192908377387543600973704636722924289890246441050523353961015115065840197621851278441343454937750240753341010114309 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanH0) + ((q11EdgeS003G020082E2AtanDown * q11EdgeS003G020082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G020082E2AtanUp - q11EdgeS003G020082E2AtanDown)) = q11EdgeS003G020082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d051aa63a2894d11 : q11EdgeS003G020082E2AtanShifted.lo = N3.frac (952070446384833642146167654174538756536622120654163862910421484083939507468647361873177533589443952797007323708444818472529017466109445629496442945415570341766918443661265419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f880e55c230ad71b : q11EdgeS003G020082E2AtanShifted.hi = N3.frac (952070446386052887451389926283042787716241464774005076870607723180017973727865960720528393652343050749086086117569073304596077750001075277812563084194003178533757025025521141) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E2AtanShifted_exact : atanS q11EdgeS003G020082E2AtanReduced = q11EdgeS003G020082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G020082E2AtanReduced q11EdgeS003G020082E2AtanRatio q11EdgeS003G020082E2AtanIndex q11EdgeS003G020082E2AtanSeries q11EdgeS003G020082E2AtanShifted
    q11EdgeS003G020082E2AtanIndex_exact q11EdgeS003G020082E2AtanRatio_exact q11EdgeS003G020082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G020082E2AtanSeries.lo = N3.frac (938340908981109454199194657648784094335312870280961322304740311286652316186395438773331086305385209385746652210995779475271794596498017493454008117373090040059) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ef08edf73ea1c77
  have hBridge9 : q11EdgeS003G020082E2AtanSeries.hi = N3.frac (938340908993894167836826476424133900925892762192908377387543600973704636722924289890246441050523353961015115065840197621851278441343454937750240753341010114309) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a1b5f6512072a07
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((643501108793284386802 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (938340908981109454199194657648784094335312870280961322304740311286652316186395438773331086305385209385746652210995779475271794596498017493454008117373090040059 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (952070446384833642146167654174538756536622120654163862910421484083939507468647361873177533589443952797007323708444818472529017466109445629496442945415570341766918443661265419 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS003G020082E2AtanSeries.lo) = N3.frac (952070446384833642146167654174538756536622120654163862910421484083939507468647361873177533589443952797007323708444818472529017466109445629496442945415570341766918443661265419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((643501108793284386803 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (938340908993894167836826476424133900925892762192908377387543600973704636722924289890246441050523353961015115065840197621851278441343454937750240753341010114309 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (952070446386052887451389926283042787716241464774005076870607723180017973727865960720528393652343050749086086117569073304596077750001075277812563084194003178533757025025521141 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS003G020082E2AtanSeries.hi) = N3.frac (952070446386052887451389926283042787716241464774005076870607723180017973727865960720528393652343050749086086117569073304596077750001075277812563084194003178533757025025521141) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G020082E2AtanShifted.lo = N3.frac (952070446384833642146167654174538756536622120654163862910421484083939507468647361873177533589443952797007323708444818472529017466109445629496442945415570341766918443661265419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d051aa63a2894d11
  have hBridge21 : q11EdgeS003G020082E2AtanShifted.hi = N3.frac (952070446386052887451389926283042787716241464774005076870607723180017973727865960720528393652343050749086086117569073304596077750001075277812563084194003178533757025025521141) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f880e55c230ad71b
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (952070446384833642146167654174538756536622120654163862910421484083939507468647361873177533589443952797007323708444818472529017466109445629496442945415570341766918443661265419 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (952070446384833642146167654174538756536622120654163862910421484083939507468647361873177533589443952797007323708444818472529017466109445629496442945415570341766918443661265419 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS003G020082E2AtanSeries.lo) = q11EdgeS003G020082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (952070446386052887451389926283042787716241464774005076870607723180017973727865960720528393652343050749086086117569073304596077750001075277812563084194003178533757025025521141 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (952070446386052887451389926283042787716241464774005076870607723180017973727865960720528393652343050749086086117569073304596077750001075277812563084194003178533757025025521141 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS003G020082E2AtanSeries.hi) = q11EdgeS003G020082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G020082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2d65761f7e8735e3 : q11EdgeS003G020082E2AtanPositive.lo = N3.frac (1153508915292174106182516312613811617459161518310715519301008851972038131198016007698435783411283072113339079882235753459970214564520024304651416186589173561783053859715025419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_731bb255c9efc6b7 : q11EdgeS003G020082E2AtanPositive.hi = N3.frac (1153508915293393351494440851991982999117632868334811242525358665657389772613701645621963477422320741216541337805397297053803715334162833198358908658145306740826582601318528501) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E2AtanPositive_exact : atanP q11EdgeS003G020082E2AtanMagnitude = q11EdgeS003G020082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G020082E2AtanMagnitude q11EdgeS003G020082E2AtanReduced q11EdgeS003G020082E2AtanShifted q11EdgeS003G020082E2AtanPositive
    q11EdgeS003G020082E2AtanReduced_exact q11EdgeS003G020082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082E2AtanMagnitude = N3.frac (457274209233100936769) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (1 : Int) * 393247049725000000000 < (457274209233100936769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64027159508100936768 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G020082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G020082E2AtanShifted.lo = N3.frac (952070446384833642146167654174538756536622120654163862910421484083939507468647361873177533589443952797007323708444818472529017466109445629496442945415570341766918443661265419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d051aa63a2894d11
  have hBridge24 : q11EdgeS003G020082E2AtanShifted.hi = N3.frac (952070446386052887451389926283042787716241464774005076870607723180017973727865960720528393652343050749086086117569073304596077750001075277812563084194003178533757025025521141) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f880e55c230ad71b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (952070446386052887451389926283042787716241464774005076870607723180017973727865960720528393652343050749086086117569073304596077750001075277812563084194003178533757025025521141 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1153508915292174106182516312613811617459161518310715519301008851972038131198016007698435783411283072113339079882235753459970214564520024304651416186589173561783053859715025419 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082E2AtanShifted.hi) = N3.frac (1153508915292174106182516312613811617459161518310715519301008851972038131198016007698435783411283072113339079882235753459970214564520024304651416186589173561783053859715025419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (952070446384833642146167654174538756536622120654163862910421484083939507468647361873177533589443952797007323708444818472529017466109445629496442945415570341766918443661265419 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1153508915293393351494440851991982999117632868334811242525358665657389772613701645621963477422320741216541337805397297053803715334162833198358908658145306740826582601318528501 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082E2AtanShifted.lo) = N3.frac (1153508915293393351494440851991982999117632868334811242525358665657389772613701645621963477422320741216541337805397297053803715334162833198358908658145306740826582601318528501) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G020082E2AtanPositive.lo = N3.frac (1153508915292174106182516312613811617459161518310715519301008851972038131198016007698435783411283072113339079882235753459970214564520024304651416186589173561783053859715025419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d65761f7e8735e3
  have hBridge46 : q11EdgeS003G020082E2AtanPositive.hi = N3.frac (1153508915293393351494440851991982999117632868334811242525358665657389772613701645621963477422320741216541337805397297053803715334162833198358908658145306740826582601318528501) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_731bb255c9efc6b7
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1153508915292174106182516312613811617459161518310715519301008851972038131198016007698435783411283072113339079882235753459970214564520024304651416186589173561783053859715025419 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1153508915292174106182516312613811617459161518310715519301008851972038131198016007698435783411283072113339079882235753459970214564520024304651416186589173561783053859715025419 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082E2AtanShifted.hi) = q11EdgeS003G020082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1153508915293393351494440851991982999117632868334811242525358665657389772613701645621963477422320741216541337805397297053803715334162833198358908658145306740826582601318528501 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1153508915293393351494440851991982999117632868334811242525358665657389772613701645621963477422320741216541337805397297053803715334162833198358908658145306740826582601318528501 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082E2AtanShifted.lo) = q11EdgeS003G020082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G020082E2AtanValue_exact : atanI q11EdgeS003G020082E2AtanArgument = q11EdgeS003G020082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G020082E2AtanArgument q11EdgeS003G020082E2AtanMagnitude q11EdgeS003G020082E2AtanPositive q11EdgeS003G020082E2AtanValue
    q11EdgeS003G020082E2AtanMagnitude_exact q11EdgeS003G020082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082E2AtanArgument = N3.frac (457274209233100936769) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (0 : Int) * 393247049725000000000 ≤ (457274209233100936769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 457274209233100936769 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G020082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082E2AtanPositive.lo = N3.frac (1153508915292174106182516312613811617459161518310715519301008851972038131198016007698435783411283072113339079882235753459970214564520024304651416186589173561783053859715025419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d65761f7e8735e3
  have hBridge10 : q11EdgeS003G020082E2AtanPositive.hi = N3.frac (1153508915293393351494440851991982999117632868334811242525358665657389772613701645621963477422320741216541337805397297053803715334162833198358908658145306740826582601318528501) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_731bb255c9efc6b7
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (946169716960 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (1153508915292174106182516312613811617459161518310715519301008851972038131198016007698435783411283072113339079882235753459970214564520024304651416186589173561783053859715025419 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 740650937031797802337714716872654147024772386932973295661702146033392622744248243047385782783071277975491753321445766261062209028150955743152665369224134267547149929906438144 rfl
  have hInt13 : (1153508915292174106182516312613811617459161518310715519301008851972038131198016007698435783411283072113339079882235753459970214564520024304651416186589173561783053859715025419 : Int) * 1099511627776 < ((946169716960 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 599802516901672293432686463978247705807942530921661735631705669201974166883465987177313320024386474377796343828790082817212257527389112712185366678625337732452850070093561855 rfl
  have hBridge14 : (rdn q11EdgeS003G020082E2AtanPositive.lo) = N3.frac (946169716960) 1099511627776 := root129_rdn_cert (946169716960 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((946169716962 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1153508915293393351494440851991982999117632868334811242525358665657389772613701645621963477422320741216541337805397297053803715334162833198358908658145306740826582601318528501 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 740771880670734861539540225626536859045802933923169148791599070711998645519425463114360746490390268876145585231867344333301355285825698295764004767766599707055716003559243775 rfl
  have hInt17 : (1153508915293393351494440851991982999117632868334811242525358665657389772613701645621963477422320741216541337805397297053803715334162833198358908658145306740826582601318528501 : Int) * 1099511627776 ≤ (946169716962 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 599681573262735234230860955224364993786911983931465882501808744523368144108288767110338356317067483477142511918368504744973111269714370159574027280082872292944283996440756224 rfl
  have hBridge18 : (rup q11EdgeS003G020082E2AtanPositive.hi) = N3.frac (946169716962) 1099511627776 := root129_rup_cert (946169716962 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G020082E2AtanValue.lo = N3.frac (29567803655) (34359738368) := rfl
  have hBridge20 : q11EdgeS003G020082E2AtanValue.hi = N3.frac (473084858481) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (946169716960 : Int) * 34359738368 = (29567803655 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G020082E2AtanPositive.lo) = q11EdgeS003G020082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (946169716962 : Int) * 549755813888 = (473084858481 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G020082E2AtanPositive.hi) = q11EdgeS003G020082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G020082E2 : EV := ⟨⟨((-198856552109 : Rat) / 549755813888), ((-49714138027 : Rat) / 137438953472)⟩, ⟨((-821878952027 : Rat) / 1099511627776), ((-410939476013 : Rat) / 549755813888)⟩, ⟨((29567803655 : Rat) / 34359738368), ((473084858481 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G020082E2AtU_exact : edge q11EdgeS003G020082E2U q11EdgeS003G020082Y = q11EdgeS003G020082E2 := by
  refine q11Edge082_exact q11EdgeS003G020082E2U q11EdgeS003G020082Y q11EdgeS003G020082E2LogArgument q11EdgeS003G020082E2AtanArgument q11EdgeS003G020082E2LogValue q11EdgeS003G020082E2AtanValue q11EdgeS003G020082E2
    q11EdgeS003G020082E2LogArgument_exact q11EdgeS003G020082E2AtanArgument_exact q11EdgeS003G020082E2LogValue_exact q11EdgeS003G020082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082E2U = N3.frac (457274209233100936769) (1273591196524462405000) := rfl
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
  have hInt18 : (0 : Int) * 1273591196524462405000 ≤ (457274209233100936769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 457274209233100936769 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G020082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254718239304892481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254718239304892480 rfl
  have hInt22 : (0 : Int) * 254718239304892481 ≤ (78649409945000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78649409945000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G020082E2LogValue.lo = N3.frac (-821878952027) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G020082E2LogValue.hi = N3.frac (-410939476013) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-821878952027 : Int) * (1099511627776 : Int) = (-821878952027 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E2LogValue.lo) = N3.frac (-821878952027) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-410939476013 : Int) * (549755813888 : Int) = (-410939476013 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E2LogValue.hi) = N3.frac (-410939476013) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G020082E2AtanValue.lo = N3.frac (29567803655) (34359738368) := rfl
  have hBridge37 : q11EdgeS003G020082E2AtanValue.hi = N3.frac (473084858481) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-821878952027 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1921390579803 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1921390579803) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1400328329611795172724865761280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (457274209233100936769 : Int) * (-1921390579803 : Int) * (1400328329611795172724865761280000 : Int) = (-878602358007346144878211351476507 : Int) * 1273591196524462405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E2LogValue.lo) - (1 : Rat))) = N3.frac (-878602358007346144878211351476507) (1400328329611795172724865761280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (136750813438651872336412672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (78649409945000000 : Int) * (29567803655 : Int) * (136750813438651872336412672 : Int) = (36335786106802567952734375 : Int) * 254718239304892481 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS003G020082Y * q11EdgeS003G020082E2AtanValue.lo) = N3.frac (36335786106802567952734375) (136750813438651872336412672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1400328329611795172724865761280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (136750813438651872336412672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1400328329611795172724865761280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-878602358007346144878211351476507 : Int) * 136750813438651872336412672 + (36335786106802567952734375 : Int) * 1400328329611795172724865761280000) * (1400328329611795172724865761280000 : Int) = (-506523908273687849042211351476507 : Int) * 1400328329611795172724865761280000 * 136750813438651872336412672 := rfl
  have hBridge57 : ((q11EdgeS003G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082E2AtanValue.lo)) = N3.frac (-506523908273687849042211351476507) (1400328329611795172724865761280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-410939476013 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-960695289901 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E2LogValue.hi) - (1 : Rat)) = N3.frac (-960695289901) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (700164164805897586362432880640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (457274209233100936769 : Int) * (-960695289901 : Int) * (700164164805897586362432880640000 : Int) = (-439301179003444435334489125269869 : Int) * 1273591196524462405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E2LogValue.hi) - (1 : Rat))) = N3.frac (-439301179003444435334489125269869) (700164164805897586362432880640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2188013015018429957382602752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (78649409945000000 : Int) * (473084858481 : Int) * (2188013015018429957382602752 : Int) = (581372577710069984274140625 : Int) * 254718239304892481 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G020082Y * q11EdgeS003G020082E2AtanValue.hi) = N3.frac (581372577710069984274140625) (2188013015018429957382602752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (700164164805897586362432880640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2188013015018429957382602752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (700164164805897586362432880640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-439301179003444435334489125269869 : Int) * 2188013015018429957382602752 + (581372577710069984274140625 : Int) * 700164164805897586362432880640000) * (700164164805897586362432880640000 : Int) = (-253261954136222040366764125269869 : Int) * 700164164805897586362432880640000 * 2188013015018429957382602752 := rfl
  have hBridge77 : ((q11EdgeS003G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082E2AtanValue.hi)) = N3.frac (-253261954136222040366764125269869) (700164164805897586362432880640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1400328329611795172724865761280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-397713104218 : Int) * 1400328329611795172724865761280000 ≤ (-506523908273687849042211351476507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 849908001079881959453476486381568 rfl
  have hInt80 : (-506523908273687849042211351476507 : Int) * 1099511627776 < ((-397713104218 : Int)+1) * 1400328329611795172724865761280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 550420328531913213271389274898431 rfl
  have hBridge81 : (rdn ((q11EdgeS003G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082E2AtanValue.lo))) = N3.frac (-397713104218) 1099511627776 := root129_rdn_cert (-397713104218 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (700164164805897586362432880640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-397713104216 : Int)-1) * 700164164805897586362432880640000 < (-253261954136222040366764125269869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408558694562222766329402182598655 rfl
  have hInt84 : (-253261954136222040366764125269869 : Int) * 1099511627776 ≤ (-397713104216 : Int) * 700164164805897586362432880640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 291605470243674820033030698041344 rfl
  have hBridge85 : (rup ((q11EdgeS003G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082E2AtanValue.hi))) = N3.frac (-397713104216) 1099511627776 := root129_rup_cert (-397713104216 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G020082E2.g.lo = N3.frac (-198856552109) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-397713104218 : Int) * 549755813888 = (-198856552109 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082E2AtanValue.lo))) = q11EdgeS003G020082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G020082E2.g.hi = N3.frac (-49714138027) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-397713104216 : Int) * 137438953472 = (-49714138027 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082E2AtanValue.hi))) = q11EdgeS003G020082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G020082E2.l.lo = N3.frac (-821878952027) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-821878952027 : Int) * 1099511627776 = (-821878952027 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E2LogValue.lo) = q11EdgeS003G020082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G020082E2.l.hi = N3.frac (-410939476013) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-410939476013 : Int) * 549755813888 = (-410939476013 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E2LogValue.hi) = q11EdgeS003G020082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G020082E2.a.lo = N3.frac (29567803655) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (29567803655 : Int) * 34359738368 = (29567803655 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS003G020082E2AtanValue.lo = q11EdgeS003G020082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G020082E2.a.hi = N3.frac (473084858481) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (473084858481 : Int) * 549755813888 = (473084858481 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G020082E2AtanValue.hi = q11EdgeS003G020082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G020082E2_exact : edge (q11EdgeS003G020082X - 2) q11EdgeS003G020082Y = q11EdgeS003G020082E2 := by
  rw [q11EdgeS003G020082E2U_exact]
  exact q11EdgeS003G020082E2AtU_exact

end Li2Lean.P0.Q11Data
end
