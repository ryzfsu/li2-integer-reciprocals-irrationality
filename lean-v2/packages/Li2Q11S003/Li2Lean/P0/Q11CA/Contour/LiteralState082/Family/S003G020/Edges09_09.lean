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
def q11EdgeS003G020082F00U : Rat := ((3641252200544256949269 : Rat) / 1273591196524462405000)
def q11EdgeS003G020082F00LogArgument : Rat := ((13413360830085810250653909910427598839634361 : Rat) / 1622034535864611819557033574258384025000000)
def q11EdgeS003G020082F00AtanArgument : Rat := ((3641252200544256949269 : Rat) / 393247049725000000000)
theorem q11EdgeS003G020082F00U_exact : q11EdgeS003G020082X + frequencyEdge 0 = q11EdgeS003G020082F00U := by
  have hBridge1 : q11EdgeS003G020082X = N3.frac (3004456602282025746769) (1273591196524462405000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004456602282025746769 : Int) * 2 + (1 : Int) * 1273591196524462405000) * (1273591196524462405000 : Int) = (3641252200544256949269 : Int) * 1273591196524462405000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G020082X + frequencyEdge 0) = N3.frac (3641252200544256949269) (1273591196524462405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G020082F00U = N3.frac (3641252200544256949269) (1273591196524462405000) := rfl
  have hInt9 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3641252200544256949269 : Int) * 1273591196524462405000 = (3641252200544256949269 : Int) * 1273591196524462405000 := rfl
  have hBridge12 : (q11EdgeS003G020082X + frequencyEdge 0) = q11EdgeS003G020082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G020082F00LogArgument_exact : q11EdgeS003G020082F00U ^ 2 + q11EdgeS003G020082Y ^ 2 = q11EdgeS003G020082F00LogArgument := by
  have hBridge1 : q11EdgeS003G020082F00U = N3.frac (3641252200544256949269) (1273591196524462405000) := rfl
  have hInt2 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3641252200544256949269 : Int) * (3641252200544256949269 : Int) * (1622034535864611819557033574258384025000000 : Int) = (13258717587968393628078284910427598839634361 : Int) * 1273591196524462405000 * 1273591196524462405000 := rfl
  have hBridge6 : (q11EdgeS003G020082F00U * q11EdgeS003G020082F00U) = N3.frac (13258717587968393628078284910427598839634361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F00U ^ 2) = (q11EdgeS003G020082F00U * q11EdgeS003G020082F00U) := pow_two q11EdgeS003G020082F00U
  have hBridge8 : (q11EdgeS003G020082F00U ^ 2) = N3.frac (13258717587968393628078284910427598839634361) (1622034535864611819557033574258384025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13258717587968393628078284910427598839634361 : Int) * 64881381434584472782281342970335361 + (6185729684696664903025000000000000 : Int) * 1622034535864611819557033574258384025000000) * (1622034535864611819557033574258384025000000 : Int) = (13413360830085810250653909910427598839634361 : Int) * 1622034535864611819557033574258384025000000 * 64881381434584472782281342970335361 := rfl
  have hBridge21 : ((q11EdgeS003G020082F00U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = N3.frac (13413360830085810250653909910427598839634361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G020082F00LogArgument = N3.frac (13413360830085810250653909910427598839634361) (1622034535864611819557033574258384025000000) := rfl
  have hInt23 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13413360830085810250653909910427598839634361 : Int) * 1622034535864611819557033574258384025000000 = (13413360830085810250653909910427598839634361 : Int) * 1622034535864611819557033574258384025000000 := rfl
  have hBridge26 : ((q11EdgeS003G020082F00U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = q11EdgeS003G020082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G020082F00AtanArgument_exact : q11EdgeS003G020082F00U / q11EdgeS003G020082Y = q11EdgeS003G020082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G020082F00U = N3.frac (3641252200544256949269) (1273591196524462405000) := rfl
  have hBridge2 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78649409945000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3641252200544256949269 : Int) * 254718239304892481 * (393247049725000000000 : Int) = (3641252200544256949269 : Int) * 1273591196524462405000 * (78649409945000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G020082F00U / q11EdgeS003G020082Y) = N3.frac (3641252200544256949269) (393247049725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G020082F00AtanArgument = N3.frac (3641252200544256949269) (393247049725000000000) := rfl
  have hInt10 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3641252200544256949269 : Int) * 393247049725000000000 = (3641252200544256949269 : Int) * 393247049725000000000 := rfl
  have hBridge13 : (q11EdgeS003G020082F00U / q11EdgeS003G020082Y) = q11EdgeS003G020082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G020082F00LogK : Int := 3
def q11EdgeS003G020082F00LogDown : Rat := ((71034179385 : Rat) / 68719476736)
def q11EdgeS003G020082F00LogUp : Rat := ((1136546870161 : Rat) / 1099511627776)
def q11EdgeS003G020082F00LogY : Rat := ((2314702649 : Rat) / 139753656121)
theorem q11EdgeS003G020082F00LogK_exact : logRed q11EdgeS003G020082F00LogArgument = q11EdgeS003G020082F00LogK := by
  have hBridge1 : q11EdgeS003G020082F00LogArgument = N3.frac (13413360830085810250653909910427598839634361) (1622034535864611819557033574258384025000000) := rfl
  have hInt2 : (1622034535864611819557033574258384025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (711257649757362523884371352558108972679241 : Int) * 13413360830085810250653909910427598839634361 + (-5881721559195342718003250446503975231444919 : Int) * 1622034535864611819557033574258384025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G020082F00LogArgument.num = (13413360830085810250653909910427598839634361 : Int) ∧ q11EdgeS003G020082F00LogArgument.den = (1622034535864611819557033574258384025000000 : Nat) := N3.canonical hInt2 (711257649757362523884371352558108972679241) (-5881721559195342718003250446503975231444919) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13413360830085810250653909910427598839634361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13413360830085810250653909910427598839634361 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13413360830085810250653909910427598839634361 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1622034535864611819557033574258384025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1622034535864611819557033574258384025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1622034535864611819557033574258384025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12976276286916894556456268594067072200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13413360830085810250653909910427598839634361 : Int) * 1 * (12976276286916894556456268594067072200000000 : Int) = (13413360830085810250653909910427598839634361 : Int) * 1622034535864611819557033574258384025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G020082F00LogArgument / pow2z (3 : Int)) = N3.frac (13413360830085810250653909910427598839634361) (12976276286916894556456268594067072200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12976276286916894556456268594067072200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12976276286916894556456268594067072199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13413360830085810250653909910427598839634361 : Int) * 3 ≤ (4 : Int) * 12976276286916894556456268594067072200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11665022657410147473863344644985492281096917 rfl
  have hBridge42 : (q11EdgeS003G020082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12976276286916894556456268594067072200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12976276286916894556456268594067072199999999 rfl
  have hInt45 : (2 : Int) * 12976276286916894556456268594067072200000000 ≤ (13413360830085810250653909910427598839634361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14287529916423641639049192543148652118903083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G020082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G020082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G020082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13413360830085810250653909910427598839634361 : Int) - (Nat.log2 1622034535864611819557033574258384025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G020082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G020082F00LogDown_exact : rdn (q11EdgeS003G020082F00LogArgument / pow2z q11EdgeS003G020082F00LogK) = q11EdgeS003G020082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G020082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G020082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F00LogArgument = N3.frac (13413360830085810250653909910427598839634361) (1622034535864611819557033574258384025000000) := rfl
  have hInt10 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12976276286916894556456268594067072200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13413360830085810250653909910427598839634361 : Int) * 1 * (12976276286916894556456268594067072200000000 : Int) = (13413360830085810250653909910427598839634361 : Int) * 1622034535864611819557033574258384025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F00LogArgument / pow2z q11EdgeS003G020082F00LogK) = N3.frac (13413360830085810250653909910427598839634361) (12976276286916894556456268594067072200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12976276286916894556456268594067072200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1136546870160 : Int) * 12976276286916894556456268594067072200000000 ≤ (13413360830085810250653909910427598839634361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7665118289233562533873102336759495771611136 rfl
  have hInt18 : (13413360830085810250653909910427598839634361 : Int) * 1099511627776 < ((1136546870160 : Int)+1) * 12976276286916894556456268594067072200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5311157997683332022583166257307576428388863 rfl
  have hBridge19 : (rdn (q11EdgeS003G020082F00LogArgument / pow2z q11EdgeS003G020082F00LogK)) = N3.frac (1136546870160) 1099511627776 := root129_rdn_cert (1136546870160 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082F00LogDown = N3.frac (71034179385) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1136546870160 : Int) * 68719476736 = (71034179385 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G020082F00LogArgument / pow2z q11EdgeS003G020082F00LogK)) = q11EdgeS003G020082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082F00LogUp_exact : rup (q11EdgeS003G020082F00LogArgument / pow2z q11EdgeS003G020082F00LogK) = q11EdgeS003G020082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G020082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G020082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F00LogArgument = N3.frac (13413360830085810250653909910427598839634361) (1622034535864611819557033574258384025000000) := rfl
  have hInt10 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12976276286916894556456268594067072200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13413360830085810250653909910427598839634361 : Int) * 1 * (12976276286916894556456268594067072200000000 : Int) = (13413360830085810250653909910427598839634361 : Int) * 1622034535864611819557033574258384025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F00LogArgument / pow2z q11EdgeS003G020082F00LogK) = N3.frac (13413360830085810250653909910427598839634361) (12976276286916894556456268594067072200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12976276286916894556456268594067072200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1136546870161 : Int)-1) * 12976276286916894556456268594067072200000000 < (13413360830085810250653909910427598839634361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7665118289233562533873102336759495771611135 rfl
  have hInt18 : (13413360830085810250653909910427598839634361 : Int) * 1099511627776 ≤ (1136546870161 : Int) * 12976276286916894556456268594067072200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5311157997683332022583166257307576428388864 rfl
  have hBridge19 : (rup (q11EdgeS003G020082F00LogArgument / pow2z q11EdgeS003G020082F00LogK)) = N3.frac (1136546870161) 1099511627776 := root129_rup_cert (1136546870161 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082F00LogUp = N3.frac (1136546870161) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1136546870161 : Int) * 1099511627776 = (1136546870161 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G020082F00LogArgument / pow2z q11EdgeS003G020082F00LogK)) = q11EdgeS003G020082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082F00LogY_exact : logCoordinate q11EdgeS003G020082F00LogDown = q11EdgeS003G020082F00LogY := by
  have hBridge1 : q11EdgeS003G020082F00LogDown = N3.frac (71034179385) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((71034179385 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (2314702649 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS003G020082F00LogDown - (1 : Rat)) = N3.frac (2314702649) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((71034179385 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (139753656121 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS003G020082F00LogDown + (1 : Rat)) = N3.frac (139753656121) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2314702649 : Int) * 68719476736 * (139753656121 : Int) = (2314702649 : Int) * 68719476736 * (139753656121 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G020082F00LogDown - (1 : Rat)) / (q11EdgeS003G020082F00LogDown + (1 : Rat))) = N3.frac (2314702649) (139753656121) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G020082F00LogDown = ((q11EdgeS003G020082F00LogDown - (1 : Rat)) / (q11EdgeS003G020082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G020082F00LogDown = N3.frac (2314702649) (139753656121) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G020082F00LogY = N3.frac (2314702649) (139753656121) := rfl
  have hInt23 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2314702649 : Int) * 139753656121 = (2314702649 : Int) * 139753656121 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G020082F00LogDown = q11EdgeS003G020082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G020082F00LogH0 : Rat := ((1406943637334346913520610665866076942349423674139659971981645865252558126874834617994741185831070363421474085767924 : Rat) / 1406814975043717945358183784800287250855805306919039667400379915364050124397842027848730362266050758418276057754495)
def q11EdgeS003G020082F00LogH1 : Rat := ((24013798477521295557167914741771550564326367649540502206164643258116319693740165401819994629 : Rat) / 72029537443517374403924596210331650405575405136031219767227938295337605959415154303848379695)
def q11EdgeS003G020082F00LogH2 : Rat := ((737733275537502771358239673947579519693182468575031398417907408527264 : Rat) / 3687943586302699216048858837662502581277892438522986604684641876796895)
def q11EdgeS003G020082F00LogH3 : Rat := ((37772921964825021572601905246781148374773124239 : Rat) / 264354037661051352148820698859763610925447056533)
def q11EdgeS003G020082F00LogH4 : Rat := ((214890149026233516987860 : Rat) / 1933577355519485355897459)
def q11EdgeS003G020082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082F00LogP1 : Rat := ((5357848353287617201 : Rat) / 19531084399186720766641)
def q11EdgeS003G020082F00LogP2 : Rat := ((28706538976826831302427363560311074401 : Rat) / 381463257808154909305657574112213002778422881)
def q11EdgeS003G020082F00LogP3 : Rat := ((153805282585578437650831631834648248960084377461518371601 : Rat) / 7450391083439796396058300682146469861167459471763609302393215912721)
def q11EdgeS003G020082F00LogP4 : Rat := ((824065380028078058596099560908657698295666068708677157530969222402957508801 : Rat) / 145514217057610857381665850929962930112273545729355999529753410697651729210939705664340161)
def q11EdgeS003G020082F00LogP5 : Rat := ((4415217339384772498049226637261398977480082497119672690398688403207070029423105987556276486001 : Rat) / 2842050454633773626986229868283408587587485468523312459394706899725353786662307126967132044981920724077325369201)
def q11EdgeS003G020082F00LogP6 : Rat := ((23656064951229637814913259979285411467591309976743848929222342395731810407701826860846495854200362479238723303201 : Rat) / 55508327296199223184250020370779622382928692984049851826826400889002481582569971380244803216844459111729535522632970215501009089623841)
theorem q11EdgeS003G020082F00LogH6_exact : hsum (q11EdgeS003G020082F00LogY ^ 2) 6 0 = q11EdgeS003G020082F00LogH6 := by
  have hBridge1 : q11EdgeS003G020082F00LogY = N3.frac (2314702649) (139753656121) := rfl
  have hInt2 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2314702649 : Int) * (2314702649 : Int) * (19531084399186720766641 : Int) = (5357848353287617201 : Int) * 139753656121 * 139753656121 := rfl
  have hBridge6 : (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) = N3.frac (5357848353287617201) (19531084399186720766641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F00LogY ^ 2) = (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) := pow_two q11EdgeS003G020082F00LogY
  have hBridge8 : (q11EdgeS003G020082F00LogY ^ 2) = N3.frac (5357848353287617201) (19531084399186720766641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G020082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G020082F00LogH5_exact : hsum (q11EdgeS003G020082F00LogY ^ 2) 5 1 = q11EdgeS003G020082F00LogH5 := by
  have hBridge1 : q11EdgeS003G020082F00LogY = N3.frac (2314702649) (139753656121) := rfl
  have hInt2 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2314702649 : Int) * (2314702649 : Int) * (19531084399186720766641 : Int) = (5357848353287617201 : Int) * 139753656121 * 139753656121 := rfl
  have hBridge6 : (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) = N3.frac (5357848353287617201) (19531084399186720766641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F00LogY ^ 2) = (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) := pow_two q11EdgeS003G020082F00LogY
  have hBridge8 : (q11EdgeS003G020082F00LogY ^ 2) = N3.frac (5357848353287617201) (19531084399186720766641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5357848353287617201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19531084399186720766641 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G020082F00LogY ^ 2) * q11EdgeS003G020082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082F00LogY ^ 2) * q11EdgeS003G020082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082F00LogY ^ 2) * q11EdgeS003G020082F00LogH6)) = q11EdgeS003G020082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F00LogY ^ 2) 5 0 q11EdgeS003G020082F00LogH6 q11EdgeS003G020082F00LogH5 q11EdgeS003G020082F00LogH6_exact hBridge32
theorem q11EdgeS003G020082F00LogH4_exact : hsum (q11EdgeS003G020082F00LogY ^ 2) 4 2 = q11EdgeS003G020082F00LogH4 := by
  have hBridge1 : q11EdgeS003G020082F00LogY = N3.frac (2314702649) (139753656121) := rfl
  have hInt2 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2314702649 : Int) * (2314702649 : Int) * (19531084399186720766641 : Int) = (5357848353287617201 : Int) * 139753656121 * 139753656121 := rfl
  have hBridge6 : (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) = N3.frac (5357848353287617201) (19531084399186720766641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F00LogY ^ 2) = (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) := pow_two q11EdgeS003G020082F00LogY
  have hBridge8 : (q11EdgeS003G020082F00LogY ^ 2) = N3.frac (5357848353287617201) (19531084399186720766641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F00LogH4 = N3.frac (214890149026233516987860) (1933577355519485355897459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (214841928391053928433051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5357848353287617201 : Int) * (1 : Int) * (214841928391053928433051 : Int) = (5357848353287617201 : Int) * 19531084399186720766641 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G020082F00LogY ^ 2) * q11EdgeS003G020082F00LogH5) = N3.frac (5357848353287617201) (214841928391053928433051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214841928391053928433051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1933577355519485355897459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 214841928391053928433051 + (5357848353287617201 : Int) * 9) * (1933577355519485355897459 : Int) = (214890149026233516987860 : Int) * 9 * 214841928391053928433051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082F00LogY ^ 2) * q11EdgeS003G020082F00LogH5)) = N3.frac (214890149026233516987860) (1933577355519485355897459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1933577355519485355897459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1933577355519485355897459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214890149026233516987860 : Int) * 1933577355519485355897459 = (214890149026233516987860 : Int) * 1933577355519485355897459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082F00LogY ^ 2) * q11EdgeS003G020082F00LogH5)) = q11EdgeS003G020082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F00LogY ^ 2) 4 1 q11EdgeS003G020082F00LogH5 q11EdgeS003G020082F00LogH4 q11EdgeS003G020082F00LogH5_exact hBridge32
theorem q11EdgeS003G020082F00LogH3_exact : hsum (q11EdgeS003G020082F00LogY ^ 2) 3 3 = q11EdgeS003G020082F00LogH3 := by
  have hBridge1 : q11EdgeS003G020082F00LogY = N3.frac (2314702649) (139753656121) := rfl
  have hInt2 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2314702649 : Int) * (2314702649 : Int) * (19531084399186720766641 : Int) = (5357848353287617201 : Int) * 139753656121 * 139753656121 := rfl
  have hBridge6 : (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) = N3.frac (5357848353287617201) (19531084399186720766641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F00LogY ^ 2) = (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) := pow_two q11EdgeS003G020082F00LogY
  have hBridge8 : (q11EdgeS003G020082F00LogY ^ 2) = N3.frac (5357848353287617201) (19531084399186720766641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F00LogH3 = N3.frac (37772921964825021572601905246781148374773124239) (264354037661051352148820698859763610925447056533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F00LogH4 = N3.frac (214890149026233516987860) (1933577355519485355897459) := rfl
  have hInt19 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1933577355519485355897459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37764862523007336021260099837109087275063865219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5357848353287617201 : Int) * (214890149026233516987860 : Int) * (37764862523007336021260099837109087275063865219 : Int) = (1151348831097935905972201381723014244179860 : Int) * 19531084399186720766641 * 1933577355519485355897459 := rfl
  have hBridge23 : ((q11EdgeS003G020082F00LogY ^ 2) * q11EdgeS003G020082F00LogH4) = N3.frac (1151348831097935905972201381723014244179860) (37764862523007336021260099837109087275063865219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37764862523007336021260099837109087275063865219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (264354037661051352148820698859763610925447056533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37764862523007336021260099837109087275063865219 + (1151348831097935905972201381723014244179860 : Int) * 7) * (264354037661051352148820698859763610925447056533 : Int) = (37772921964825021572601905246781148374773124239 : Int) * 7 * 37764862523007336021260099837109087275063865219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082F00LogY ^ 2) * q11EdgeS003G020082F00LogH4)) = N3.frac (37772921964825021572601905246781148374773124239) (264354037661051352148820698859763610925447056533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (264354037661051352148820698859763610925447056533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (264354037661051352148820698859763610925447056533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37772921964825021572601905246781148374773124239 : Int) * 264354037661051352148820698859763610925447056533 = (37772921964825021572601905246781148374773124239 : Int) * 264354037661051352148820698859763610925447056533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082F00LogY ^ 2) * q11EdgeS003G020082F00LogH4)) = q11EdgeS003G020082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F00LogY ^ 2) 3 2 q11EdgeS003G020082F00LogH4 q11EdgeS003G020082F00LogH3 q11EdgeS003G020082F00LogH4_exact hBridge32
theorem q11EdgeS003G020082F00LogH2_exact : hsum (q11EdgeS003G020082F00LogY ^ 2) 2 4 = q11EdgeS003G020082F00LogH2 := by
  have hBridge1 : q11EdgeS003G020082F00LogY = N3.frac (2314702649) (139753656121) := rfl
  have hInt2 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2314702649 : Int) * (2314702649 : Int) * (19531084399186720766641 : Int) = (5357848353287617201 : Int) * 139753656121 * 139753656121 := rfl
  have hBridge6 : (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) = N3.frac (5357848353287617201) (19531084399186720766641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F00LogY ^ 2) = (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) := pow_two q11EdgeS003G020082F00LogY
  have hBridge8 : (q11EdgeS003G020082F00LogY ^ 2) = N3.frac (5357848353287617201) (19531084399186720766641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F00LogH2 = N3.frac (737733275537502771358239673947579519693182468575031398417907408527264) (3687943586302699216048858837662502581277892438522986604684641876796895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F00LogH3 = N3.frac (37772921964825021572601905246781148374773124239) (264354037661051352148820698859763610925447056533) := rfl
  have hInt19 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (264354037661051352148820698859763610925447056533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (737588717260539843209771767532500516255578487704597320936928375359379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5357848353287617201 : Int) * (37772921964825021572601905246781148374773124239 : Int) * (737588717260539843209771767532500516255578487704597320936928375359379 : Int) = (28911655392585629693581283015800687520796174086815496195806633577 : Int) * 19531084399186720766641 * 264354037661051352148820698859763610925447056533 := rfl
  have hBridge23 : ((q11EdgeS003G020082F00LogY ^ 2) * q11EdgeS003G020082F00LogH3) = N3.frac (28911655392585629693581283015800687520796174086815496195806633577) (737588717260539843209771767532500516255578487704597320936928375359379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (737588717260539843209771767532500516255578487704597320936928375359379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3687943586302699216048858837662502581277892438522986604684641876796895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 737588717260539843209771767532500516255578487704597320936928375359379 + (28911655392585629693581283015800687520796174086815496195806633577 : Int) * 5) * (3687943586302699216048858837662502581277892438522986604684641876796895 : Int) = (737733275537502771358239673947579519693182468575031398417907408527264 : Int) * 5 * 737588717260539843209771767532500516255578487704597320936928375359379 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082F00LogY ^ 2) * q11EdgeS003G020082F00LogH3)) = N3.frac (737733275537502771358239673947579519693182468575031398417907408527264) (3687943586302699216048858837662502581277892438522986604684641876796895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3687943586302699216048858837662502581277892438522986604684641876796895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3687943586302699216048858837662502581277892438522986604684641876796895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (737733275537502771358239673947579519693182468575031398417907408527264 : Int) * 3687943586302699216048858837662502581277892438522986604684641876796895 = (737733275537502771358239673947579519693182468575031398417907408527264 : Int) * 3687943586302699216048858837662502581277892438522986604684641876796895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082F00LogY ^ 2) * q11EdgeS003G020082F00LogH3)) = q11EdgeS003G020082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F00LogY ^ 2) 2 3 q11EdgeS003G020082F00LogH3 q11EdgeS003G020082F00LogH2 q11EdgeS003G020082F00LogH3_exact hBridge32
theorem q11EdgeS003G020082F00LogH1_exact : hsum (q11EdgeS003G020082F00LogY ^ 2) 1 5 = q11EdgeS003G020082F00LogH1 := by
  have hBridge1 : q11EdgeS003G020082F00LogY = N3.frac (2314702649) (139753656121) := rfl
  have hInt2 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2314702649 : Int) * (2314702649 : Int) * (19531084399186720766641 : Int) = (5357848353287617201 : Int) * 139753656121 * 139753656121 := rfl
  have hBridge6 : (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) = N3.frac (5357848353287617201) (19531084399186720766641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F00LogY ^ 2) = (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) := pow_two q11EdgeS003G020082F00LogY
  have hBridge8 : (q11EdgeS003G020082F00LogY ^ 2) = N3.frac (5357848353287617201) (19531084399186720766641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F00LogH1 = N3.frac (24013798477521295557167914741771550564326367649540502206164643258116319693740165401819994629) (72029537443517374403924596210331650405575405136031219767227938295337605959415154303848379695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F00LogH2 = N3.frac (737733275537502771358239673947579519693182468575031398417907408527264) (3687943586302699216048858837662502581277892438522986604684641876796895) := rfl
  have hInt19 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3687943586302699216048858837662502581277892438522986604684641876796895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72029537443517374403924596210331650405575405136031219767227938295337605959415154303848379695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5357848353287617201 : Int) * (737733275537502771358239673947579519693182468575031398417907408527264 : Int) * (72029537443517374403924596210331650405575405136031219767227938295337605959415154303848379695 : Int) = (3952663015504089193049338327667095801232604196762283755330493003784373935113967203868064 : Int) * 19531084399186720766641 * 3687943586302699216048858837662502581277892438522986604684641876796895 := rfl
  have hBridge23 : ((q11EdgeS003G020082F00LogY ^ 2) * q11EdgeS003G020082F00LogH2) = N3.frac (3952663015504089193049338327667095801232604196762283755330493003784373935113967203868064) (72029537443517374403924596210331650405575405136031219767227938295337605959415154303848379695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72029537443517374403924596210331650405575405136031219767227938295337605959415154303848379695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72029537443517374403924596210331650405575405136031219767227938295337605959415154303848379695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72029537443517374403924596210331650405575405136031219767227938295337605959415154303848379695 + (3952663015504089193049338327667095801232604196762283755330493003784373935113967203868064 : Int) * 3) * (72029537443517374403924596210331650405575405136031219767227938295337605959415154303848379695 : Int) = (24013798477521295557167914741771550564326367649540502206164643258116319693740165401819994629 : Int) * 3 * 72029537443517374403924596210331650405575405136031219767227938295337605959415154303848379695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082F00LogY ^ 2) * q11EdgeS003G020082F00LogH2)) = N3.frac (24013798477521295557167914741771550564326367649540502206164643258116319693740165401819994629) (72029537443517374403924596210331650405575405136031219767227938295337605959415154303848379695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72029537443517374403924596210331650405575405136031219767227938295337605959415154303848379695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72029537443517374403924596210331650405575405136031219767227938295337605959415154303848379695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24013798477521295557167914741771550564326367649540502206164643258116319693740165401819994629 : Int) * 72029537443517374403924596210331650405575405136031219767227938295337605959415154303848379695 = (24013798477521295557167914741771550564326367649540502206164643258116319693740165401819994629 : Int) * 72029537443517374403924596210331650405575405136031219767227938295337605959415154303848379695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082F00LogY ^ 2) * q11EdgeS003G020082F00LogH2)) = q11EdgeS003G020082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F00LogY ^ 2) 1 4 q11EdgeS003G020082F00LogH2 q11EdgeS003G020082F00LogH1 q11EdgeS003G020082F00LogH2_exact hBridge32
theorem q11EdgeS003G020082F00LogH0_exact : hsum (q11EdgeS003G020082F00LogY ^ 2) 0 6 = q11EdgeS003G020082F00LogH0 := by
  have hBridge1 : q11EdgeS003G020082F00LogY = N3.frac (2314702649) (139753656121) := rfl
  have hInt2 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2314702649 : Int) * (2314702649 : Int) * (19531084399186720766641 : Int) = (5357848353287617201 : Int) * 139753656121 * 139753656121 := rfl
  have hBridge6 : (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) = N3.frac (5357848353287617201) (19531084399186720766641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F00LogY ^ 2) = (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) := pow_two q11EdgeS003G020082F00LogY
  have hBridge8 : (q11EdgeS003G020082F00LogY ^ 2) = N3.frac (5357848353287617201) (19531084399186720766641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082F00LogH0 = N3.frac (1406943637334346913520610665866076942349423674139659971981645865252558126874834617994741185831070363421474085767924) (1406814975043717945358183784800287250855805306919039667400379915364050124397842027848730362266050758418276057754495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082F00LogH1 = N3.frac (24013798477521295557167914741771550564326367649540502206164643258116319693740165401819994629) (72029537443517374403924596210331650405575405136031219767227938295337605959415154303848379695) := rfl
  have hInt19 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72029537443517374403924596210331650405575405136031219767227938295337605959415154303848379695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1406814975043717945358183784800287250855805306919039667400379915364050124397842027848730362266050758418276057754495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5357848353287617201 : Int) * (24013798477521295557167914741771550564326367649540502206164643258116319693740165401819994629 : Int) * (1406814975043717945358183784800287250855805306919039667400379915364050124397842027848730362266050758418276057754495 : Int) = (128662290628968162426881065789691493618367220620304581265949888508002476992590146010823565019605003198028013429 : Int) * 19531084399186720766641 * 72029537443517374403924596210331650405575405136031219767227938295337605959415154303848379695 := rfl
  have hBridge23 : ((q11EdgeS003G020082F00LogY ^ 2) * q11EdgeS003G020082F00LogH1) = N3.frac (128662290628968162426881065789691493618367220620304581265949888508002476992590146010823565019605003198028013429) (1406814975043717945358183784800287250855805306919039667400379915364050124397842027848730362266050758418276057754495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1406814975043717945358183784800287250855805306919039667400379915364050124397842027848730362266050758418276057754495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1406814975043717945358183784800287250855805306919039667400379915364050124397842027848730362266050758418276057754495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1406814975043717945358183784800287250855805306919039667400379915364050124397842027848730362266050758418276057754495 + (128662290628968162426881065789691493618367220620304581265949888508002476992590146010823565019605003198028013429 : Int) * 1) * (1406814975043717945358183784800287250855805306919039667400379915364050124397842027848730362266050758418276057754495 : Int) = (1406943637334346913520610665866076942349423674139659971981645865252558126874834617994741185831070363421474085767924 : Int) * 1 * 1406814975043717945358183784800287250855805306919039667400379915364050124397842027848730362266050758418276057754495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082F00LogY ^ 2) * q11EdgeS003G020082F00LogH1)) = N3.frac (1406943637334346913520610665866076942349423674139659971981645865252558126874834617994741185831070363421474085767924) (1406814975043717945358183784800287250855805306919039667400379915364050124397842027848730362266050758418276057754495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1406814975043717945358183784800287250855805306919039667400379915364050124397842027848730362266050758418276057754495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1406814975043717945358183784800287250855805306919039667400379915364050124397842027848730362266050758418276057754495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1406943637334346913520610665866076942349423674139659971981645865252558126874834617994741185831070363421474085767924 : Int) * 1406814975043717945358183784800287250855805306919039667400379915364050124397842027848730362266050758418276057754495 = (1406943637334346913520610665866076942349423674139659971981645865252558126874834617994741185831070363421474085767924 : Int) * 1406814975043717945358183784800287250855805306919039667400379915364050124397842027848730362266050758418276057754495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082F00LogY ^ 2) * q11EdgeS003G020082F00LogH1)) = q11EdgeS003G020082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082F00LogY ^ 2) 0 5 q11EdgeS003G020082F00LogH1 q11EdgeS003G020082F00LogH0 q11EdgeS003G020082F00LogH1_exact hBridge32
theorem q11EdgeS003G020082F00LogP0_exact : (q11EdgeS003G020082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G020082F00LogP0 := by
  have hBridge1 : q11EdgeS003G020082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G020082F00LogP1_exact : (q11EdgeS003G020082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G020082F00LogP1 := by
  have hBridge1 : q11EdgeS003G020082F00LogP1 = N3.frac (5357848353287617201) (19531084399186720766641) := rfl
  have hBridge2 : q11EdgeS003G020082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082F00LogY = N3.frac (2314702649) (139753656121) := rfl
  have hInt4 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2314702649 : Int) * (2314702649 : Int) * (19531084399186720766641 : Int) = (5357848353287617201 : Int) * 139753656121 * 139753656121 := rfl
  have hBridge8 : (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) = N3.frac (5357848353287617201) (19531084399186720766641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F00LogY ^ 2) = (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) := pow_two q11EdgeS003G020082F00LogY
  have hBridge10 : (q11EdgeS003G020082F00LogY ^ 2) = N3.frac (5357848353287617201) (19531084399186720766641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5357848353287617201 : Int) * (19531084399186720766641 : Int) = (5357848353287617201 : Int) * 1 * 19531084399186720766641 := rfl
  have hBridge15 : (q11EdgeS003G020082F00LogP0 * (q11EdgeS003G020082F00LogY ^ 2)) = N3.frac (5357848353287617201) (19531084399186720766641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5357848353287617201 : Int) * 19531084399186720766641 = (5357848353287617201 : Int) * 19531084399186720766641 := rfl
  have hBridge19 : (q11EdgeS003G020082F00LogP0 * (q11EdgeS003G020082F00LogY ^ 2)) = q11EdgeS003G020082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F00LogY ^ 2) 0 q11EdgeS003G020082F00LogP0 q11EdgeS003G020082F00LogP1 q11EdgeS003G020082F00LogP0_exact hBridge19
theorem q11EdgeS003G020082F00LogP2_exact : (q11EdgeS003G020082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G020082F00LogP2 := by
  have hBridge1 : q11EdgeS003G020082F00LogP2 = N3.frac (28706538976826831302427363560311074401) (381463257808154909305657574112213002778422881) := rfl
  have hBridge2 : q11EdgeS003G020082F00LogP1 = N3.frac (5357848353287617201) (19531084399186720766641) := rfl
  have hBridge3 : q11EdgeS003G020082F00LogY = N3.frac (2314702649) (139753656121) := rfl
  have hInt4 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2314702649 : Int) * (2314702649 : Int) * (19531084399186720766641 : Int) = (5357848353287617201 : Int) * 139753656121 * 139753656121 := rfl
  have hBridge8 : (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) = N3.frac (5357848353287617201) (19531084399186720766641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F00LogY ^ 2) = (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) := pow_two q11EdgeS003G020082F00LogY
  have hBridge10 : (q11EdgeS003G020082F00LogY ^ 2) = N3.frac (5357848353287617201) (19531084399186720766641) := hBridge9.trans hBridge8
  have hInt11 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (381463257808154909305657574112213002778422881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5357848353287617201 : Int) * (5357848353287617201 : Int) * (381463257808154909305657574112213002778422881 : Int) = (28706538976826831302427363560311074401 : Int) * 19531084399186720766641 * 19531084399186720766641 := rfl
  have hBridge15 : (q11EdgeS003G020082F00LogP1 * (q11EdgeS003G020082F00LogY ^ 2)) = N3.frac (28706538976826831302427363560311074401) (381463257808154909305657574112213002778422881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (381463257808154909305657574112213002778422881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (381463257808154909305657574112213002778422881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28706538976826831302427363560311074401 : Int) * 381463257808154909305657574112213002778422881 = (28706538976826831302427363560311074401 : Int) * 381463257808154909305657574112213002778422881 := rfl
  have hBridge19 : (q11EdgeS003G020082F00LogP1 * (q11EdgeS003G020082F00LogY ^ 2)) = q11EdgeS003G020082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F00LogY ^ 2) 1 q11EdgeS003G020082F00LogP1 q11EdgeS003G020082F00LogP2 q11EdgeS003G020082F00LogP1_exact hBridge19
theorem q11EdgeS003G020082F00LogP3_exact : (q11EdgeS003G020082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G020082F00LogP3 := by
  have hBridge1 : q11EdgeS003G020082F00LogP3 = N3.frac (153805282585578437650831631834648248960084377461518371601) (7450391083439796396058300682146469861167459471763609302393215912721) := rfl
  have hBridge2 : q11EdgeS003G020082F00LogP2 = N3.frac (28706538976826831302427363560311074401) (381463257808154909305657574112213002778422881) := rfl
  have hBridge3 : q11EdgeS003G020082F00LogY = N3.frac (2314702649) (139753656121) := rfl
  have hInt4 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2314702649 : Int) * (2314702649 : Int) * (19531084399186720766641 : Int) = (5357848353287617201 : Int) * 139753656121 * 139753656121 := rfl
  have hBridge8 : (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) = N3.frac (5357848353287617201) (19531084399186720766641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F00LogY ^ 2) = (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) := pow_two q11EdgeS003G020082F00LogY
  have hBridge10 : (q11EdgeS003G020082F00LogY ^ 2) = N3.frac (5357848353287617201) (19531084399186720766641) := hBridge9.trans hBridge8
  have hInt11 : (381463257808154909305657574112213002778422881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7450391083439796396058300682146469861167459471763609302393215912721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28706538976826831302427363560311074401 : Int) * (5357848353287617201 : Int) * (7450391083439796396058300682146469861167459471763609302393215912721 : Int) = (153805282585578437650831631834648248960084377461518371601 : Int) * 381463257808154909305657574112213002778422881 * 19531084399186720766641 := rfl
  have hBridge15 : (q11EdgeS003G020082F00LogP2 * (q11EdgeS003G020082F00LogY ^ 2)) = N3.frac (153805282585578437650831631834648248960084377461518371601) (7450391083439796396058300682146469861167459471763609302393215912721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7450391083439796396058300682146469861167459471763609302393215912721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7450391083439796396058300682146469861167459471763609302393215912721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (153805282585578437650831631834648248960084377461518371601 : Int) * 7450391083439796396058300682146469861167459471763609302393215912721 = (153805282585578437650831631834648248960084377461518371601 : Int) * 7450391083439796396058300682146469861167459471763609302393215912721 := rfl
  have hBridge19 : (q11EdgeS003G020082F00LogP2 * (q11EdgeS003G020082F00LogY ^ 2)) = q11EdgeS003G020082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F00LogY ^ 2) 2 q11EdgeS003G020082F00LogP2 q11EdgeS003G020082F00LogP3 q11EdgeS003G020082F00LogP2_exact hBridge19
theorem q11EdgeS003G020082F00LogP4_exact : (q11EdgeS003G020082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G020082F00LogP4 := by
  have hBridge1 : q11EdgeS003G020082F00LogP4 = N3.frac (824065380028078058596099560908657698295666068708677157530969222402957508801) (145514217057610857381665850929962930112273545729355999529753410697651729210939705664340161) := rfl
  have hBridge2 : q11EdgeS003G020082F00LogP3 = N3.frac (153805282585578437650831631834648248960084377461518371601) (7450391083439796396058300682146469861167459471763609302393215912721) := rfl
  have hBridge3 : q11EdgeS003G020082F00LogY = N3.frac (2314702649) (139753656121) := rfl
  have hInt4 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2314702649 : Int) * (2314702649 : Int) * (19531084399186720766641 : Int) = (5357848353287617201 : Int) * 139753656121 * 139753656121 := rfl
  have hBridge8 : (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) = N3.frac (5357848353287617201) (19531084399186720766641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F00LogY ^ 2) = (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) := pow_two q11EdgeS003G020082F00LogY
  have hBridge10 : (q11EdgeS003G020082F00LogY ^ 2) = N3.frac (5357848353287617201) (19531084399186720766641) := hBridge9.trans hBridge8
  have hInt11 : (7450391083439796396058300682146469861167459471763609302393215912721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145514217057610857381665850929962930112273545729355999529753410697651729210939705664340161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153805282585578437650831631834648248960084377461518371601 : Int) * (5357848353287617201 : Int) * (145514217057610857381665850929962930112273545729355999529753410697651729210939705664340161 : Int) = (824065380028078058596099560908657698295666068708677157530969222402957508801 : Int) * 7450391083439796396058300682146469861167459471763609302393215912721 * 19531084399186720766641 := rfl
  have hBridge15 : (q11EdgeS003G020082F00LogP3 * (q11EdgeS003G020082F00LogY ^ 2)) = N3.frac (824065380028078058596099560908657698295666068708677157530969222402957508801) (145514217057610857381665850929962930112273545729355999529753410697651729210939705664340161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145514217057610857381665850929962930112273545729355999529753410697651729210939705664340161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145514217057610857381665850929962930112273545729355999529753410697651729210939705664340161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (824065380028078058596099560908657698295666068708677157530969222402957508801 : Int) * 145514217057610857381665850929962930112273545729355999529753410697651729210939705664340161 = (824065380028078058596099560908657698295666068708677157530969222402957508801 : Int) * 145514217057610857381665850929962930112273545729355999529753410697651729210939705664340161 := rfl
  have hBridge19 : (q11EdgeS003G020082F00LogP3 * (q11EdgeS003G020082F00LogY ^ 2)) = q11EdgeS003G020082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F00LogY ^ 2) 3 q11EdgeS003G020082F00LogP3 q11EdgeS003G020082F00LogP4 q11EdgeS003G020082F00LogP3_exact hBridge19
theorem q11EdgeS003G020082F00LogP5_exact : (q11EdgeS003G020082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G020082F00LogP5 := by
  have hBridge1 : q11EdgeS003G020082F00LogP5 = N3.frac (4415217339384772498049226637261398977480082497119672690398688403207070029423105987556276486001) (2842050454633773626986229868283408587587485468523312459394706899725353786662307126967132044981920724077325369201) := rfl
  have hBridge2 : q11EdgeS003G020082F00LogP4 = N3.frac (824065380028078058596099560908657698295666068708677157530969222402957508801) (145514217057610857381665850929962930112273545729355999529753410697651729210939705664340161) := rfl
  have hBridge3 : q11EdgeS003G020082F00LogY = N3.frac (2314702649) (139753656121) := rfl
  have hInt4 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2314702649 : Int) * (2314702649 : Int) * (19531084399186720766641 : Int) = (5357848353287617201 : Int) * 139753656121 * 139753656121 := rfl
  have hBridge8 : (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) = N3.frac (5357848353287617201) (19531084399186720766641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F00LogY ^ 2) = (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) := pow_two q11EdgeS003G020082F00LogY
  have hBridge10 : (q11EdgeS003G020082F00LogY ^ 2) = N3.frac (5357848353287617201) (19531084399186720766641) := hBridge9.trans hBridge8
  have hInt11 : (145514217057610857381665850929962930112273545729355999529753410697651729210939705664340161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2842050454633773626986229868283408587587485468523312459394706899725353786662307126967132044981920724077325369201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (824065380028078058596099560908657698295666068708677157530969222402957508801 : Int) * (5357848353287617201 : Int) * (2842050454633773626986229868283408587587485468523312459394706899725353786662307126967132044981920724077325369201 : Int) = (4415217339384772498049226637261398977480082497119672690398688403207070029423105987556276486001 : Int) * 145514217057610857381665850929962930112273545729355999529753410697651729210939705664340161 * 19531084399186720766641 := rfl
  have hBridge15 : (q11EdgeS003G020082F00LogP4 * (q11EdgeS003G020082F00LogY ^ 2)) = N3.frac (4415217339384772498049226637261398977480082497119672690398688403207070029423105987556276486001) (2842050454633773626986229868283408587587485468523312459394706899725353786662307126967132044981920724077325369201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2842050454633773626986229868283408587587485468523312459394706899725353786662307126967132044981920724077325369201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2842050454633773626986229868283408587587485468523312459394706899725353786662307126967132044981920724077325369201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4415217339384772498049226637261398977480082497119672690398688403207070029423105987556276486001 : Int) * 2842050454633773626986229868283408587587485468523312459394706899725353786662307126967132044981920724077325369201 = (4415217339384772498049226637261398977480082497119672690398688403207070029423105987556276486001 : Int) * 2842050454633773626986229868283408587587485468523312459394706899725353786662307126967132044981920724077325369201 := rfl
  have hBridge19 : (q11EdgeS003G020082F00LogP4 * (q11EdgeS003G020082F00LogY ^ 2)) = q11EdgeS003G020082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F00LogY ^ 2) 4 q11EdgeS003G020082F00LogP4 q11EdgeS003G020082F00LogP5 q11EdgeS003G020082F00LogP4_exact hBridge19
theorem q11EdgeS003G020082F00LogP6_exact : (q11EdgeS003G020082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G020082F00LogP6 := by
  have hBridge1 : q11EdgeS003G020082F00LogP6 = N3.frac (23656064951229637814913259979285411467591309976743848929222342395731810407701826860846495854200362479238723303201) (55508327296199223184250020370779622382928692984049851826826400889002481582569971380244803216844459111729535522632970215501009089623841) := rfl
  have hBridge2 : q11EdgeS003G020082F00LogP5 = N3.frac (4415217339384772498049226637261398977480082497119672690398688403207070029423105987556276486001) (2842050454633773626986229868283408587587485468523312459394706899725353786662307126967132044981920724077325369201) := rfl
  have hBridge3 : q11EdgeS003G020082F00LogY = N3.frac (2314702649) (139753656121) := rfl
  have hInt4 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2314702649 : Int) * (2314702649 : Int) * (19531084399186720766641 : Int) = (5357848353287617201 : Int) * 139753656121 * 139753656121 := rfl
  have hBridge8 : (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) = N3.frac (5357848353287617201) (19531084399186720766641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F00LogY ^ 2) = (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) := pow_two q11EdgeS003G020082F00LogY
  have hBridge10 : (q11EdgeS003G020082F00LogY ^ 2) = N3.frac (5357848353287617201) (19531084399186720766641) := hBridge9.trans hBridge8
  have hInt11 : (2842050454633773626986229868283408587587485468523312459394706899725353786662307126967132044981920724077325369201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55508327296199223184250020370779622382928692984049851826826400889002481582569971380244803216844459111729535522632970215501009089623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4415217339384772498049226637261398977480082497119672690398688403207070029423105987556276486001 : Int) * (5357848353287617201 : Int) * (55508327296199223184250020370779622382928692984049851826826400889002481582569971380244803216844459111729535522632970215501009089623841 : Int) = (23656064951229637814913259979285411467591309976743848929222342395731810407701826860846495854200362479238723303201 : Int) * 2842050454633773626986229868283408587587485468523312459394706899725353786662307126967132044981920724077325369201 * 19531084399186720766641 := rfl
  have hBridge15 : (q11EdgeS003G020082F00LogP5 * (q11EdgeS003G020082F00LogY ^ 2)) = N3.frac (23656064951229637814913259979285411467591309976743848929222342395731810407701826860846495854200362479238723303201) (55508327296199223184250020370779622382928692984049851826826400889002481582569971380244803216844459111729535522632970215501009089623841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55508327296199223184250020370779622382928692984049851826826400889002481582569971380244803216844459111729535522632970215501009089623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (55508327296199223184250020370779622382928692984049851826826400889002481582569971380244803216844459111729535522632970215501009089623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23656064951229637814913259979285411467591309976743848929222342395731810407701826860846495854200362479238723303201 : Int) * 55508327296199223184250020370779622382928692984049851826826400889002481582569971380244803216844459111729535522632970215501009089623841 = (23656064951229637814913259979285411467591309976743848929222342395731810407701826860846495854200362479238723303201 : Int) * 55508327296199223184250020370779622382928692984049851826826400889002481582569971380244803216844459111729535522632970215501009089623841 := rfl
  have hBridge19 : (q11EdgeS003G020082F00LogP5 * (q11EdgeS003G020082F00LogY ^ 2)) = q11EdgeS003G020082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F00LogY ^ 2) 5 q11EdgeS003G020082F00LogP5 q11EdgeS003G020082F00LogP6 q11EdgeS003G020082F00LogP5_exact hBridge19
def q11EdgeS003G020082F00LogPositive : QI := ⟨((4536709615 : Rat) / 2147483648), ((1161397661441 : Rat) / 549755813888)⟩
theorem q11EdgeS003G020082F00LogPositive_exact : logPos q11EdgeS003G020082F00LogArgument q11EdgeS003G020082F00LogK = q11EdgeS003G020082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G020082F00LogArgument q11EdgeS003G020082F00LogK q11EdgeS003G020082F00LogDown q11EdgeS003G020082F00LogUp q11EdgeS003G020082F00LogY q11EdgeS003G020082F00LogH0 q11EdgeS003G020082F00LogP6 q11EdgeS003G020082F00LogPositive
    q11EdgeS003G020082F00LogDown_exact q11EdgeS003G020082F00LogUp_exact q11EdgeS003G020082F00LogY_exact q11EdgeS003G020082F00LogH0_exact q11EdgeS003G020082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F00LogDown = N3.frac (71034179385) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G020082F00LogUp = N3.frac (1136546870161) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G020082F00LogY = N3.frac (2314702649) (139753656121) := rfl
  have hBridge7 : q11EdgeS003G020082F00LogH0 = N3.frac (1406943637334346913520610665866076942349423674139659971981645865252558126874834617994741185831070363421474085767924) (1406814975043717945358183784800287250855805306919039667400379915364050124397842027848730362266050758418276057754495) := rfl
  have hBridge8 : q11EdgeS003G020082F00LogP6 = N3.frac (23656064951229637814913259979285411467591309976743848929222342395731810407701826860846495854200362479238723303201) (55508327296199223184250020370779622382928692984049851826826400889002481582569971380244803216844459111729535522632970215501009089623841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (71034179385 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71034179384 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G020082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (139753656121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139753656120 rfl
  have hInt15 : (0 : Int) * 139753656121 ≤ (2314702649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2314702649 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G020082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1406814975043717945358183784800287250855805306919039667400379915364050124397842027848730362266050758418276057754495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (196607536248132954676904284834097611118122677819690331665430908716542545610903286954452768454581412004718998057069229672013895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2314702649 : Int) * (1406943637334346913520610665866076942349423674139659971981645865252558126874834617994741185831070363421474085767924 : Int) * (196607536248132954676904284834097611118122677819690331665430908716542545610903286954452768454581412004718998057069229672013895 : Int) = (3256656164331508099411131424377862177694031262154383733105181463679993350303657781709330490912579836717078769811866882030676 : Int) * 139753656121 * 1406814975043717945358183784800287250855805306919039667400379915364050124397842027848730362266050758418276057754495 := rfl
  have hBridge21 : (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogH0) = N3.frac (3256656164331508099411131424377862177694031262154383733105181463679993350303657781709330490912579836717078769811866882030676) (196607536248132954676904284834097611118122677819690331665430908716542545610903286954452768454581412004718998057069229672013895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (196607536248132954676904284834097611118122677819690331665430908716542545610903286954452768454581412004718998057069229672013895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (196607536248132954676904284834097611118122677819690331665430908716542545610903286954452768454581412004718998057069229672013895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3256656164331508099411131424377862177694031262154383733105181463679993350303657781709330490912579836717078769811866882030676 : Int) * (196607536248132954676904284834097611118122677819690331665430908716542545610903286954452768454581412004718998057069229672013895 : Int) = (6513312328663016198822262848755724355388062524308767466210362927359986700607315563418660981825159673434157539623733764061352 : Int) * 1 * 196607536248132954676904284834097611118122677819690331665430908716542545610903286954452768454581412004718998057069229672013895 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogH0)) = N3.frac (6513312328663016198822262848755724355388062524308767466210362927359986700607315563418660981825159673434157539623733764061352) (196607536248132954676904284834097611118122677819690331665430908716542545610903286954452768454581412004718998057069229672013895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (55508327296199223184250020370779622382928692984049851826826400889002481582569971380244803216844459111729535522632970215501009089623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7757491684804943947199007970185180263178051140156888330127300472605741501806119647695543961564195133444894624989102131993963288039785544357180761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2314702649 : Int) * (23656064951229637814913259979285411467591309976743848929222342395731810407701826860846495854200362479238723303201 : Int) * (7757491684804943947199007970185180263178051140156888330127300472605741501806119647695543961564195133444894624989102131993963288039785544357180761 : Int) = (54756756207527298457490294579277627051088582852549115510926769453385427844273188636940738336085096807454080333297384879449 : Int) * 139753656121 * 55508327296199223184250020370779622382928692984049851826826400889002481582569971380244803216844459111729535522632970215501009089623841 := rfl
  have hBridge31 : (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogP6) = N3.frac (54756756207527298457490294579277627051088582852549115510926769453385427844273188636940738336085096807454080333297384879449) (7757491684804943947199007970185180263178051140156888330127300472605741501806119647695543961564195133444894624989102131993963288039785544357180761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (139753656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (2314702649 : Int) * (2314702649 : Int) * (19531084399186720766641 : Int) = (5357848353287617201 : Int) * 139753656121 * 139753656121 := rfl
  have hBridge36 : (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) = N3.frac (5357848353287617201) (19531084399186720766641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G020082F00LogY ^ 2) = (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogY) := pow_two q11EdgeS003G020082F00LogY
  have hBridge38 : (q11EdgeS003G020082F00LogY ^ 2) = N3.frac (5357848353287617201) (19531084399186720766641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 19531084399186720766641 - (5357848353287617201 : Int) * 1) * (19531084399186720766641 : Int) = (19525726550833433149440 : Int) * 1 * 19531084399186720766641 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G020082F00LogY ^ 2)) = N3.frac (19525726550833433149440) (19531084399186720766641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (7757491684804943947199007970185180263178051140156888330127300472605741501806119647695543961564195133444894624989102131993963288039785544357180761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (19531084399186720766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7755363617402255069098377931171974114019022134132486798007193852692241312456059558757731387847111883155271380719778286237967576792067654014730240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19525726550833433149440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (54756756207527298457490294579277627051088582852549115510926769453385427844273188636940738336085096807454080333297384879449 : Int) * 19531084399186720766641 * (7755363617402255069098377931171974114019022134132486798007193852692241312456059558757731387847111883155271380719778286237967576792067654014730240 : Int) = (54756756207527298457490294579277627051088582852549115510926769453385427844273188636940738336085096807454080333297384879449 : Int) * 7757491684804943947199007970185180263178051140156888330127300472605741501806119647695543961564195133444894624989102131993963288039785544357180761 * (19525726550833433149440 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogP6) / ((1 : Rat) - (q11EdgeS003G020082F00LogY ^ 2))) = N3.frac (54756756207527298457490294579277627051088582852549115510926769453385427844273188636940738336085096807454080333297384879449) (7755363617402255069098377931171974114019022134132486798007193852692241312456059558757731387847111883155271380719778286237967576792067654014730240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7755363617402255069098377931171974114019022134132486798007193852692241312456059558757731387847111883155271380719778286237967576792067654014730240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3877681808701127534549188965585987057009511067066243399003596926346120656228029779378865693923555941577635690359889143118983788396033827007365120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (54756756207527298457490294579277627051088582852549115510926769453385427844273188636940738336085096807454080333297384879449 : Int) * (3877681808701127534549188965585987057009511067066243399003596926346120656228029779378865693923555941577635690359889143118983788396033827007365120 : Int) = (54756756207527298457490294579277627051088582852549115510926769453385427844273188636940738336085096807454080333297384879449 : Int) * 1 * 7755363617402255069098377931171974114019022134132486798007193852692241312456059558757731387847111883155271380719778286237967576792067654014730240 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogP6) / ((1 : Rat) - (q11EdgeS003G020082F00LogY ^ 2)))) = N3.frac (54756756207527298457490294579277627051088582852549115510926769453385427844273188636940738336085096807454080333297384879449) (3877681808701127534549188965585987057009511067066243399003596926346120656228029779378865693923555941577635690359889143118983788396033827007365120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G020082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G020082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G020082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G020082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1136546870161 : Int) * 68719476736 - (71034179385 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS003G020082F00LogUp - q11EdgeS003G020082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1136546870160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (71034179385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1136546870160 : Int) = (1 : Int) * 1099511627776 * (71034179385 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G020082F00LogUp - q11EdgeS003G020082F00LogDown) / q11EdgeS003G020082F00LogDown) = N3.frac (1) (1136546870160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (196607536248132954676904284834097611118122677819690331665430908716542545610903286954452768454581412004718998057069229672013895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3877681808701127534549188965585987057009511067066243399003596926346120656228029779378865693923555941577635690359889143118983788396033827007365120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (127963499687137208640123235864337572881313865213186032167118698569421981655524982719502567899477346072061977781876341722926465017069116291243048960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6513312328663016198822262848755724355388062524308767466210362927359986700607315563418660981825159673434157539623733764061352 : Int) * 3877681808701127534549188965585987057009511067066243399003596926346120656228029779378865693923555941577635690359889143118983788396033827007365120 - (54756756207527298457490294579277627051088582852549115510926769453385427844273188636940738336085096807454080333297384879449 : Int) * 196607536248132954676904284834097611118122677819690331665430908716542545610903286954452768454581412004718998057069229672013895) * (127963499687137208640123235864337572881313865213186032167118698569421981655524982719502567899477346072061977781876341722926465017069116291243048960 : Int) = (4239238515654873060124457507447233507661180077568727441499787540907763388648479892654559176514356663738742454780740097998217568643978469057126279 : Int) * 196607536248132954676904284834097611118122677819690331665430908716542545610903286954452768454581412004718998057069229672013895 * 3877681808701127534549188965585987057009511067066243399003596926346120656228029779378865693923555941577635690359889143118983788396033827007365120 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogP6) / ((1 : Rat) - (q11EdgeS003G020082F00LogY ^ 2))))) = N3.frac (4239238515654873060124457507447233507661180077568727441499787540907763388648479892654559176514356663738742454780740097998217568643978469057126279) (127963499687137208640123235864337572881313865213186032167118698569421981655524982719502567899477346072061977781876341722926465017069116291243048960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G020082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (127963499687137208640123235864337572881313865213186032167118698569421981655524982719502567899477346072061977781876341722926465017069116291243048960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (12203550308908196319591830812867886818057428857153514115058774811689565816452501556349045553157553298193166521251329586308142186839019421696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4239238515654873060124457507447233507661180077568727441499787540907763388648479892654559176514356663738742454780740097998217568643978469057126279 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 127963499687137208640123235864337572881313865213186032167118698569421981655524982719502567899477346072061977781876341722926465017069116291243048960) * (12203550308908196319591830812867886818057428857153514115058774811689565816452501556349045553157553298193166521251329586308142186839019421696000000000000000000000 : Int) = (25780854757673518435023527702689271970848659727871604909939926892042330742237962702389056212682192314466184177940336742850099734604126639015296749801858140218071 : Int) * 127963499687137208640123235864337572881313865213186032167118698569421981655524982719502567899477346072061977781876341722926465017069116291243048960 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogP6) / ((1 : Rat) - (q11EdgeS003G020082F00LogY ^ 2))))) + ((q11EdgeS003G020082F00LogK : Rat) * L2.lo)) = N3.frac (25780854757673518435023527702689271970848659727871604909939926892042330742237962702389056212682192314466184177940336742850099734604126639015296749801858140218071) (12203550308908196319591830812867886818057428857153514115058774811689565816452501556349045553157553298193166521251329586308142186839019421696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (196607536248132954676904284834097611118122677819690331665430908716542545610903286954452768454581412004718998057069229672013895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3877681808701127534549188965585987057009511067066243399003596926346120656228029779378865693923555941577635690359889143118983788396033827007365120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (127963499687137208640123235864337572881313865213186032167118698569421981655524982719502567899477346072061977781876341722926465017069116291243048960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6513312328663016198822262848755724355388062524308767466210362927359986700607315563418660981825159673434157539623733764061352 : Int) * 3877681808701127534549188965585987057009511067066243399003596926346120656228029779378865693923555941577635690359889143118983788396033827007365120 + (54756756207527298457490294579277627051088582852549115510926769453385427844273188636940738336085096807454080333297384879449 : Int) * 196607536248132954676904284834097611118122677819690331665430908716542545610903286954452768454581412004718998057069229672013895) * (127963499687137208640123235864337572881313865213186032167118698569421981655524982719502567899477346072061977781876341722926465017069116291243048960 : Int) = (4239238515654873060128071453356930309359374437010959764885159387376031630272201059438482614752078694188780543510921714387509537945976096459169913 : Int) * 196607536248132954676904284834097611118122677819690331665430908716542545610903286954452768454581412004718998057069229672013895 * 3877681808701127534549188965585987057009511067066243399003596926346120656228029779378865693923555941577635690359889143118983788396033827007365120 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogP6) / ((1 : Rat) - (q11EdgeS003G020082F00LogY ^ 2))))) = N3.frac (4239238515654873060128071453356930309359374437010959764885159387376031630272201059438482614752078694188780543510921714387509537945976096459169913) (127963499687137208640123235864337572881313865213186032167118698569421981655524982719502567899477346072061977781876341722926465017069116291243048960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (127963499687137208640123235864337572881313865213186032167118698569421981655524982719502567899477346072061977781876341722926465017069116291243048960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1136546870160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (127963499687137208640123235864337572881313865213186032167118698569421981655524982719502567899477346072061977781876341722926465017069116291243048960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4239238515654873060128071453356930309359374437010959764885159387376031630272201059438482614752078694188780543510921714387509537945976096459169913 : Int) * 1136546870160 + (1 : Int) * 127963499687137208640123235864337572881313865213186032167118698569421981655524982719502567899477346072061977781876341722926465017069116291243048960) * (127963499687137208640123235864337572881313865213186032167118698569421981655524982719502567899477346072061977781876341722926465017069116291243048960 : Int) = (4239238515767462785239120197543217529344003507067501484105361328622754159163549268450671675883849105133992226968224366964176189019204427856846969 : Int) * 127963499687137208640123235864337572881313865213186032167118698569421981655524982719502567899477346072061977781876341722926465017069116291243048960 * 1136546870160 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogP6) / ((1 : Rat) - (q11EdgeS003G020082F00LogY ^ 2))))) + ((q11EdgeS003G020082F00LogUp - q11EdgeS003G020082F00LogDown) / q11EdgeS003G020082F00LogDown)) = N3.frac (4239238515767462785239120197543217529344003507067501484105361328622754159163549268450671675883849105133992226968224366964176189019204427856846969) (127963499687137208640123235864337572881313865213186032167118698569421981655524982719502567899477346072061977781876341722926465017069116291243048960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G020082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (127963499687137208640123235864337572881313865213186032167118698569421981655524982719502567899477346072061977781876341722926465017069116291243048960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (12203550308908196319591830812867886818057428857153514115058774811689565816452501556349045553157553298193166521251329586308142186839019421696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4239238515767462785239120197543217529344003507067501484105361328622754159163549268450671675883849105133992226968224366964176189019204427856846969 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 127963499687137208640123235864337572881313865213186032167118698569421981655524982719502567899477346072061977781876341722926465017069116291243048960) * (12203550308908196319591830812867886818057428857153514115058774811689565816452501556349045553157553298193166521251329586308142186839019421696000000000000000000000 : Int) = (25780854757684255827973447707453580485215114151498675028009529418073305022310787702341790057852792002953595436245496913136482844051687424687341511941293655514409 : Int) * 127963499687137208640123235864337572881313865213186032167118698569421981655524982719502567899477346072061977781876341722926465017069116291243048960 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogP6) / ((1 : Rat) - (q11EdgeS003G020082F00LogY ^ 2))))) + ((q11EdgeS003G020082F00LogUp - q11EdgeS003G020082F00LogDown) / q11EdgeS003G020082F00LogDown)) + ((q11EdgeS003G020082F00LogK : Rat) * L2.hi)) = N3.frac (25780854757684255827973447707453580485215114151498675028009529418073305022310787702341790057852792002953595436245496913136482844051687424687341511941293655514409) (12203550308908196319591830812867886818057428857153514115058774811689565816452501556349045553157553298193166521251329586308142186839019421696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (12203550308908196319591830812867886818057428857153514115058774811689565816452501556349045553157553298193166521251329586308142186839019421696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2322795322880 : Int) * 12203550308908196319591830812867886818057428857153514115058774811689565816452501556349045553157553298193166521251329586308142186839019421696000000000000000000000 ≤ (25780854757673518435023527702689271970848659727871604909939926892042330742237962702389056212682192314466184177940336742850099734604126639015296749801858140218071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3506670817128710455915177067180200905519293843018590548223466541229479282283260828135709859585887655007595082777130706839471629601681933843249220607296820740096 rfl
  have hInt114 : (25780854757673518435023527702689271970848659727871604909939926892042330742237962702389056212682192314466184177940336742850099734604126639015296749801858140218071 : Int) * 1099511627776 < ((2322795322880 : Int)+1) * 12203550308908196319591830812867886818057428857153514115058774811689565816452501556349045553157553298193166521251329586308142186839019421696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8696879491779485863676653745687685912538135014134923566835308270460086534169240728213335693571665643185571438474198879468670557237337487852750779392703179259903 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogP6) / ((1 : Rat) - (q11EdgeS003G020082F00LogY ^ 2))))) + ((q11EdgeS003G020082F00LogK : Rat) * L2.lo))) = N3.frac (2322795322880) 1099511627776 := root129_rdn_cert (2322795322880 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (12203550308908196319591830812867886818057428857153514115058774811689565816452501556349045553157553298193166521251329586308142186839019421696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2322795322882 : Int)-1) * 12203550308908196319591830812867886818057428857153514115058774811689565816452501556349045553157553298193166521251329586308142186839019421696000000000000000000000 < (25780854757684255827973447707453580485215114151498675028009529418073305022310787702341790057852792002953595436245496913136482844051687424687341511941293655514409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3109008908657605023713876112428898779377604482262260694802635007601448986648272436600284213300414260269486333508241876771253009738057030412728925869238212624383 rfl
  have hInt118 : (25780854757684255827973447707453580485215114151498675028009529418073305022310787702341790057852792002953595436245496913136482844051687424687341511941293655514409 : Int) * 1099511627776 ≤ (2322795322882 : Int) * 12203550308908196319591830812867886818057428857153514115058774811689565816452501556349045553157553298193166521251329586308142186839019421696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9094541400250591295877954700438988038679824374891253420256139804088116829804229119748761339857139037923680187743087709536889177100962391283271074130761787375616 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogP6) / ((1 : Rat) - (q11EdgeS003G020082F00LogY ^ 2))))) + ((q11EdgeS003G020082F00LogUp - q11EdgeS003G020082F00LogDown) / q11EdgeS003G020082F00LogDown)) + ((q11EdgeS003G020082F00LogK : Rat) * L2.hi))) = N3.frac (2322795322882) 1099511627776 := root129_rup_cert (2322795322882 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G020082F00LogPositive.lo = N3.frac (4536709615) (2147483648) := rfl
  have hBridge121 : q11EdgeS003G020082F00LogPositive.hi = N3.frac (1161397661441) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2322795322880 : Int) * 2147483648 = (4536709615 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogP6) / ((1 : Rat) - (q11EdgeS003G020082F00LogY ^ 2))))) + ((q11EdgeS003G020082F00LogK : Rat) * L2.lo))) = q11EdgeS003G020082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2322795322882 : Int) * 549755813888 = (1161397661441 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082F00LogY * q11EdgeS003G020082F00LogP6) / ((1 : Rat) - (q11EdgeS003G020082F00LogY ^ 2))))) + ((q11EdgeS003G020082F00LogUp - q11EdgeS003G020082F00LogDown) / q11EdgeS003G020082F00LogDown)) + ((q11EdgeS003G020082F00LogK : Rat) * L2.hi))) = q11EdgeS003G020082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G020082F00LogValue : QI := ⟨((4536709615 : Rat) / 2147483648), ((1161397661441 : Rat) / 549755813888)⟩
theorem q11EdgeS003G020082F00LogValue_exact : logI q11EdgeS003G020082F00LogArgument = q11EdgeS003G020082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G020082F00LogArgument q11EdgeS003G020082F00LogK q11EdgeS003G020082F00LogPositive q11EdgeS003G020082F00LogValue q11EdgeS003G020082F00LogK_exact q11EdgeS003G020082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F00LogArgument = N3.frac (13413360830085810250653909910427598839634361) (1622034535864611819557033574258384025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1622034535864611819557033574258384025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1622034535864611819557033574258384024999999 rfl
  have hInt7 : (0 : Int) * 1622034535864611819557033574258384025000000 < (13413360830085810250653909910427598839634361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13413360830085810250653909910427598839634360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G020082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082F00LogPositive.lo = N3.frac (4536709615) (2147483648) := rfl
  have hBridge10 : q11EdgeS003G020082F00LogPositive.hi = N3.frac (1161397661441) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G020082F00LogValue.lo = N3.frac (4536709615) (2147483648) := rfl
  have hBridge12 : q11EdgeS003G020082F00LogValue.hi = N3.frac (1161397661441) (549755813888) := rfl
  have hInt13 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4536709615 : Int) * 2147483648 = (4536709615 : Int) * 2147483648 := rfl
  have hBridge16 : q11EdgeS003G020082F00LogPositive.lo = q11EdgeS003G020082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1161397661441 : Int) * 549755813888 = (1161397661441 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G020082F00LogPositive.hi = q11EdgeS003G020082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G020082F00AtanMagnitude : Rat := ((3641252200544256949269 : Rat) / 393247049725000000000)
def q11EdgeS003G020082F00AtanReduced : Rat := ((393247049725000000000 : Rat) / 3641252200544256949269)
def q11EdgeS003G020082F00AtanRatio : Rat := ((393247049725000000000 : Rat) / 3641252200544256949269)
def q11EdgeS003G020082F00AtanDown : Rat := ((118744783373 : Rat) / 1099511627776)
def q11EdgeS003G020082F00AtanUp : Rat := ((59372391687 : Rat) / 549755813888)
def q11EdgeS003G020082F00AtanIndex : Nat := 0
theorem q11EdgeS003G020082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G020082F00AtanArgument = q11EdgeS003G020082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G020082F00AtanArgument = N3.frac (3641252200544256949269) (393247049725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (0 : Int) * 393247049725000000000 ≤ (3641252200544256949269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3641252200544256949269 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G020082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G020082F00AtanMagnitude = N3.frac (3641252200544256949269) (393247049725000000000) := rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3641252200544256949269 : Int) * 393247049725000000000 = (3641252200544256949269 : Int) * 393247049725000000000 := rfl
  have hBridge11 : q11EdgeS003G020082F00AtanArgument = q11EdgeS003G020082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G020082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G020082F00AtanMagnitude = q11EdgeS003G020082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G020082F00AtanMagnitude = N3.frac (3641252200544256949269) (393247049725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (1 : Int) * 393247049725000000000 < (3641252200544256949269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3248005150819256949268 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G020082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3641252200544256949269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3641252200544256949269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 393247049725000000000 * (3641252200544256949269 : Int) = (393247049725000000000 : Int) * 1 * (3641252200544256949269 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G020082F00AtanMagnitude) = N3.frac (393247049725000000000) (3641252200544256949269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G020082F00AtanReduced = N3.frac (393247049725000000000) (3641252200544256949269) := rfl
  have hInt14 : (3641252200544256949269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3641252200544256949269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (393247049725000000000 : Int) * 3641252200544256949269 = (393247049725000000000 : Int) * 3641252200544256949269 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G020082F00AtanMagnitude) = q11EdgeS003G020082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G020082F00AtanIndex_exact : atIdx q11EdgeS003G020082F00AtanReduced = q11EdgeS003G020082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G020082F00AtanReduced = N3.frac (393247049725000000000) (3641252200544256949269) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3641252200544256949269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3641252200544256949268 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (393247049725000000000 : Int) * 8 < (1 : Int) * 3641252200544256949269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495275802744256949268 rfl
  have hBridge13 : q11EdgeS003G020082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G020082F00AtanIndex]
theorem q11EdgeS003G020082F00AtanRatio_exact : (q11EdgeS003G020082F00AtanReduced - (q11EdgeS003G020082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G020082F00AtanReduced * ((q11EdgeS003G020082F00AtanIndex : Rat) / 4)) = q11EdgeS003G020082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G020082F00AtanReduced = N3.frac (393247049725000000000) (3641252200544256949269) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G020082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G020082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G020082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G020082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3641252200544256949269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3641252200544256949269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((393247049725000000000 : Int) * 1 - (0 : Int) * 3641252200544256949269) * (3641252200544256949269 : Int) = (393247049725000000000 : Int) * 3641252200544256949269 * 1 := rfl
  have hBridge16 : (q11EdgeS003G020082F00AtanReduced - ((q11EdgeS003G020082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (393247049725000000000) (3641252200544256949269) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3641252200544256949269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (393247049725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3641252200544256949269 * 1 := rfl
  have hBridge22 : (q11EdgeS003G020082F00AtanReduced * ((q11EdgeS003G020082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G020082F00AtanReduced * ((q11EdgeS003G020082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3641252200544256949269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3641252200544256949269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (393247049725000000000 : Int) * 1 * (3641252200544256949269 : Int) = (393247049725000000000 : Int) * 3641252200544256949269 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082F00AtanReduced - ((q11EdgeS003G020082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082F00AtanReduced * ((q11EdgeS003G020082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (393247049725000000000) (3641252200544256949269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G020082F00AtanRatio = N3.frac (393247049725000000000) (3641252200544256949269) := rfl
  have hInt35 : (3641252200544256949269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3641252200544256949269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (393247049725000000000 : Int) * 3641252200544256949269 = (393247049725000000000 : Int) * 3641252200544256949269 := rfl
  have hBridge38 : ((q11EdgeS003G020082F00AtanReduced - ((q11EdgeS003G020082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082F00AtanReduced * ((q11EdgeS003G020082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G020082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G020082F00AtanDown_exact : rdn q11EdgeS003G020082F00AtanRatio = q11EdgeS003G020082F00AtanDown := by
  have hBridge1 : q11EdgeS003G020082F00AtanRatio = N3.frac (393247049725000000000) (3641252200544256949269) := rfl
  have hInt2 : 0 < (3641252200544256949269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (118744783373 : Int) * 3641252200544256949269 ≤ (393247049725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1157019021402744295663 rfl
  have hInt4 : (393247049725000000000 : Int) * 1099511627776 < ((118744783373 : Int)+1) * 3641252200544256949269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2484233179141512653605 rfl
  have hBridge5 : (rdn q11EdgeS003G020082F00AtanRatio) = N3.frac (118744783373) 1099511627776 := root129_rdn_cert (118744783373 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082F00AtanDown = N3.frac (118744783373) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118744783373 : Int) * 1099511627776 = (118744783373 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G020082F00AtanRatio) = q11EdgeS003G020082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G020082F00AtanUp_exact : rup q11EdgeS003G020082F00AtanRatio = q11EdgeS003G020082F00AtanUp := by
  have hBridge1 : q11EdgeS003G020082F00AtanRatio = N3.frac (393247049725000000000) (3641252200544256949269) := rfl
  have hInt2 : 0 < (3641252200544256949269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((118744783374 : Int)-1) * 3641252200544256949269 < (393247049725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1157019021402744295662 rfl
  have hInt4 : (393247049725000000000 : Int) * 1099511627776 ≤ (118744783374 : Int) * 3641252200544256949269 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2484233179141512653606 rfl
  have hBridge5 : (rup q11EdgeS003G020082F00AtanRatio) = N3.frac (118744783374) 1099511627776 := root129_rup_cert (118744783374 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082F00AtanUp = N3.frac (59372391687) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118744783374 : Int) * 549755813888 = (59372391687 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G020082F00AtanRatio) = q11EdgeS003G020082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G020082F00AtanH0 : Rat := ((8912950841630825993859698634350672602248761620930950163820975358781585901597639741338625942371969790549868609434928967681453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G020082F00AtanH1 : Rat := ((2449942779573819098360584515467442039383154780376417224069555219842932971661568738101619751247055003 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G020082F00AtanH2 : Rat := ((1214315885713562973493863640985674609474682610327397546392999153685781624413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G020082F00AtanH3 : Rat := ((143388626817253088054265050081211815909673007770799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G020082F00AtanH4 : Rat := ((13171281103556214646453775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G020082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082F00AtanP1 : Rat := ((14100323578300697257129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G020082F00AtanP2 : Rat := ((198819125012782579333162353415568903941322641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G020082F00AtanP3 : Rat := ((2803413996234852120315176127837030810069152857497790093709126357689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G020082F00AtanP4 : Rat := ((39529044470848467476688239512456931033363650075165422960283841938460790464953960459214881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G020082F00AtanP5 : Rat := ((557372317780001454876027746322441006729304979192474054781646811422402419595701249452472146444115653989520136649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G020082F00AtanP6 : Rat := ((7859130034285463458218836894383368723753333089203856753418617542400158637633860669694832923723909402791337335534377341323267569420721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G020082F00AtanH6_exact : hsum (-q11EdgeS003G020082F00AtanDown ^ 2) 6 0 = q11EdgeS003G020082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G020082F00AtanDown = N3.frac (118744783373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118744783373 : Int) * (118744783373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14100323578300697257129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F00AtanDown ^ 2) = (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) := pow_two q11EdgeS003G020082F00AtanDown
  have hBridge8 : (q11EdgeS003G020082F00AtanDown ^ 2) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F00AtanDown ^ 2)) = N3.frac (-14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G020082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G020082F00AtanH5_exact : hsum (-q11EdgeS003G020082F00AtanDown ^ 2) 5 1 = q11EdgeS003G020082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G020082F00AtanDown = N3.frac (118744783373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118744783373 : Int) * (118744783373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14100323578300697257129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F00AtanDown ^ 2) = (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) := pow_two q11EdgeS003G020082F00AtanDown
  have hBridge8 : (q11EdgeS003G020082F00AtanDown ^ 2) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F00AtanDown ^ 2)) = N3.frac (-14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14100323578300697257129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F00AtanDown ^ 2)) * q11EdgeS003G020082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082F00AtanDown ^ 2)) * q11EdgeS003G020082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082F00AtanDown ^ 2)) * q11EdgeS003G020082F00AtanH6)) = q11EdgeS003G020082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F00AtanDown ^ 2) 5 0 q11EdgeS003G020082F00AtanH6 q11EdgeS003G020082F00AtanH5 q11EdgeS003G020082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5a7acdabb0f229c4 : q11EdgeS003G020082F00AtanH4 = N3.frac (13171281103556214646453775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G020082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F00AtanH4_exact : hsum (-q11EdgeS003G020082F00AtanDown ^ 2) 4 2 = q11EdgeS003G020082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G020082F00AtanDown = N3.frac (118744783373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118744783373 : Int) * (118744783373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14100323578300697257129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F00AtanDown ^ 2) = (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) := pow_two q11EdgeS003G020082F00AtanDown
  have hBridge8 : (q11EdgeS003G020082F00AtanDown ^ 2) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F00AtanDown ^ 2)) = N3.frac (-14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F00AtanH4 = N3.frac (13171281103556214646453775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a7acdabb0f229c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14100323578300697257129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14100323578300697257129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F00AtanDown ^ 2)) * q11EdgeS003G020082F00AtanH5) = N3.frac (-14100323578300697257129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14100323578300697257129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13171281103556214646453775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082F00AtanDown ^ 2)) * q11EdgeS003G020082F00AtanH5)) = N3.frac (13171281103556214646453775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13171281103556214646453775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13171281103556214646453775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082F00AtanDown ^ 2)) * q11EdgeS003G020082F00AtanH5)) = q11EdgeS003G020082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F00AtanDown ^ 2) 4 1 q11EdgeS003G020082F00AtanH5 q11EdgeS003G020082F00AtanH4 q11EdgeS003G020082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_85238cabad30acce : q11EdgeS003G020082F00AtanH3 = N3.frac (143388626817253088054265050081211815909673007770799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G020082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F00AtanH3_exact : hsum (-q11EdgeS003G020082F00AtanDown ^ 2) 3 3 = q11EdgeS003G020082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G020082F00AtanDown = N3.frac (118744783373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118744783373 : Int) * (118744783373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14100323578300697257129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F00AtanDown ^ 2) = (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) := pow_two q11EdgeS003G020082F00AtanDown
  have hBridge8 : (q11EdgeS003G020082F00AtanDown ^ 2) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F00AtanDown ^ 2)) = N3.frac (-14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F00AtanH3 = N3.frac (143388626817253088054265050081211815909673007770799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_85238cabad30acce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F00AtanH4 = N3.frac (13171281103556214646453775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a7acdabb0f229c4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14100323578300697257129 : Int) * (13171281103556214646453775 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-185719325500900121128535479671457576609187711975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F00AtanDown ^ 2)) * q11EdgeS003G020082F00AtanH4) = N3.frac (-185719325500900121128535479671457576609187711975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-185719325500900121128535479671457576609187711975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143388626817253088054265050081211815909673007770799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082F00AtanDown ^ 2)) * q11EdgeS003G020082F00AtanH4)) = N3.frac (143388626817253088054265050081211815909673007770799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143388626817253088054265050081211815909673007770799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143388626817253088054265050081211815909673007770799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082F00AtanDown ^ 2)) * q11EdgeS003G020082F00AtanH4)) = q11EdgeS003G020082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F00AtanDown ^ 2) 3 2 q11EdgeS003G020082F00AtanH4 q11EdgeS003G020082F00AtanH3 q11EdgeS003G020082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_065947282f91231a : q11EdgeS003G020082F00AtanH2 = N3.frac (1214315885713562973493863640985674609474682610327397546392999153685781624413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G020082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F00AtanH2_exact : hsum (-q11EdgeS003G020082F00AtanDown ^ 2) 2 4 = q11EdgeS003G020082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G020082F00AtanDown = N3.frac (118744783373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118744783373 : Int) * (118744783373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14100323578300697257129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F00AtanDown ^ 2) = (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) := pow_two q11EdgeS003G020082F00AtanDown
  have hBridge8 : (q11EdgeS003G020082F00AtanDown ^ 2) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F00AtanDown ^ 2)) = N3.frac (-14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F00AtanH2 = N3.frac (1214315885713562973493863640985674609474682610327397546392999153685781624413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_065947282f91231a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F00AtanH3 = N3.frac (143388626817253088054265050081211815909673007770799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_85238cabad30acce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14100323578300697257129 : Int) * (143388626817253088054265050081211815909673007770799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2021826035571473381472305405833584398752746041481278317054788762000776071 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F00AtanDown ^ 2)) * q11EdgeS003G020082F00AtanH3) = N3.frac (-2021826035571473381472305405833584398752746041481278317054788762000776071) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2021826035571473381472305405833584398752746041481278317054788762000776071 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214315885713562973493863640985674609474682610327397546392999153685781624413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082F00AtanDown ^ 2)) * q11EdgeS003G020082F00AtanH3)) = N3.frac (1214315885713562973493863640985674609474682610327397546392999153685781624413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214315885713562973493863640985674609474682610327397546392999153685781624413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214315885713562973493863640985674609474682610327397546392999153685781624413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082F00AtanDown ^ 2)) * q11EdgeS003G020082F00AtanH3)) = q11EdgeS003G020082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F00AtanDown ^ 2) 2 3 q11EdgeS003G020082F00AtanH3 q11EdgeS003G020082F00AtanH2 q11EdgeS003G020082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7afbdb70e880cfc3 : q11EdgeS003G020082F00AtanH1 = N3.frac (2449942779573819098360584515467442039383154780376417224069555219842932971661568738101619751247055003) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G020082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F00AtanH1_exact : hsum (-q11EdgeS003G020082F00AtanDown ^ 2) 1 5 = q11EdgeS003G020082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G020082F00AtanDown = N3.frac (118744783373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118744783373 : Int) * (118744783373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14100323578300697257129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F00AtanDown ^ 2) = (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) := pow_two q11EdgeS003G020082F00AtanDown
  have hBridge8 : (q11EdgeS003G020082F00AtanDown ^ 2) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F00AtanDown ^ 2)) = N3.frac (-14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F00AtanH1 = N3.frac (2449942779573819098360584515467442039383154780376417224069555219842932971661568738101619751247055003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7afbdb70e880cfc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F00AtanH2 = N3.frac (1214315885713562973493863640985674609474682610327397546392999153685781624413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_065947282f91231a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14100323578300697257129 : Int) * (1214315885713562973493863640985674609474682610327397546392999153685781624413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-17122246914832046805665555158390652982968942945516725219277837191730811615071097174901459164690277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F00AtanDown ^ 2)) * q11EdgeS003G020082F00AtanH2) = N3.frac (-17122246914832046805665555158390652982968942945516725219277837191730811615071097174901459164690277) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-17122246914832046805665555158390652982968942945516725219277837191730811615071097174901459164690277 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2449942779573819098360584515467442039383154780376417224069555219842932971661568738101619751247055003 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082F00AtanDown ^ 2)) * q11EdgeS003G020082F00AtanH2)) = N3.frac (2449942779573819098360584515467442039383154780376417224069555219842932971661568738101619751247055003) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2449942779573819098360584515467442039383154780376417224069555219842932971661568738101619751247055003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2449942779573819098360584515467442039383154780376417224069555219842932971661568738101619751247055003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082F00AtanDown ^ 2)) * q11EdgeS003G020082F00AtanH2)) = q11EdgeS003G020082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F00AtanDown ^ 2) 1 4 q11EdgeS003G020082F00AtanH2 q11EdgeS003G020082F00AtanH1 q11EdgeS003G020082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f29ca33cf787993f : q11EdgeS003G020082F00AtanH0 = N3.frac (8912950841630825993859698634350672602248761620930950163820975358781585901597639741338625942371969790549868609434928967681453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G020082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F00AtanH0_exact : hsum (-q11EdgeS003G020082F00AtanDown ^ 2) 0 6 = q11EdgeS003G020082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G020082F00AtanDown = N3.frac (118744783373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118744783373 : Int) * (118744783373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14100323578300697257129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082F00AtanDown ^ 2) = (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) := pow_two q11EdgeS003G020082F00AtanDown
  have hBridge8 : (q11EdgeS003G020082F00AtanDown ^ 2) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082F00AtanDown ^ 2)) = N3.frac (-14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082F00AtanH0 = N3.frac (8912950841630825993859698634350672602248761620930950163820975358781585901597639741338625942371969790549868609434928967681453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f29ca33cf787993f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082F00AtanH1 = N3.frac (2449942779573819098360584515467442039383154780376417224069555219842932971661568738101619751247055003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7afbdb70e880cfc3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14100323578300697257129 : Int) * (2449942779573819098360584515467442039383154780376417224069555219842932971661568738101619751247055003 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-34544985940312269298061296639763542303668951222309308137259311631758108690714998053095206743707795375535881450641096866387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082F00AtanDown ^ 2)) * q11EdgeS003G020082F00AtanH1) = N3.frac (-34544985940312269298061296639763542303668951222309308137259311631758108690714998053095206743707795375535881450641096866387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-34544985940312269298061296639763542303668951222309308137259311631758108690714998053095206743707795375535881450641096866387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8912950841630825993859698634350672602248761620930950163820975358781585901597639741338625942371969790549868609434928967681453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082F00AtanDown ^ 2)) * q11EdgeS003G020082F00AtanH1)) = N3.frac (8912950841630825993859698634350672602248761620930950163820975358781585901597639741338625942371969790549868609434928967681453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8912950841630825993859698634350672602248761620930950163820975358781585901597639741338625942371969790549868609434928967681453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8912950841630825993859698634350672602248761620930950163820975358781585901597639741338625942371969790549868609434928967681453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082F00AtanDown ^ 2)) * q11EdgeS003G020082F00AtanH1)) = q11EdgeS003G020082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082F00AtanDown ^ 2) 0 5 q11EdgeS003G020082F00AtanH1 q11EdgeS003G020082F00AtanH0 q11EdgeS003G020082F00AtanH1_exact hBridge33
theorem q11EdgeS003G020082F00AtanP0_exact : (q11EdgeS003G020082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G020082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G020082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7eb926d638c82d4c : q11EdgeS003G020082F00AtanP1 = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G020082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F00AtanP1_exact : (q11EdgeS003G020082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G020082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G020082F00AtanP1 = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7eb926d638c82d4c
  have hBridge2 : q11EdgeS003G020082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082F00AtanDown = N3.frac (118744783373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118744783373 : Int) * (118744783373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14100323578300697257129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F00AtanDown ^ 2) = (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) := pow_two q11EdgeS003G020082F00AtanDown
  have hBridge10 : (q11EdgeS003G020082F00AtanDown ^ 2) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14100323578300697257129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14100323578300697257129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F00AtanP0 * (q11EdgeS003G020082F00AtanDown ^ 2)) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14100323578300697257129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14100323578300697257129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F00AtanP0 * (q11EdgeS003G020082F00AtanDown ^ 2)) = q11EdgeS003G020082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F00AtanDown ^ 2) 0 q11EdgeS003G020082F00AtanP0 q11EdgeS003G020082F00AtanP1 q11EdgeS003G020082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b329fe207a7b613b : q11EdgeS003G020082F00AtanP2 = N3.frac (198819125012782579333162353415568903941322641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G020082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F00AtanP2_exact : (q11EdgeS003G020082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G020082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G020082F00AtanP2 = N3.frac (198819125012782579333162353415568903941322641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b329fe207a7b613b
  have hBridge2 : q11EdgeS003G020082F00AtanP1 = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7eb926d638c82d4c
  have hBridge3 : q11EdgeS003G020082F00AtanDown = N3.frac (118744783373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118744783373 : Int) * (118744783373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14100323578300697257129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F00AtanDown ^ 2) = (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) := pow_two q11EdgeS003G020082F00AtanDown
  have hBridge10 : (q11EdgeS003G020082F00AtanDown ^ 2) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14100323578300697257129 : Int) * (14100323578300697257129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (198819125012782579333162353415568903941322641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F00AtanP1 * (q11EdgeS003G020082F00AtanDown ^ 2)) = N3.frac (198819125012782579333162353415568903941322641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (198819125012782579333162353415568903941322641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (198819125012782579333162353415568903941322641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F00AtanP1 * (q11EdgeS003G020082F00AtanDown ^ 2)) = q11EdgeS003G020082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F00AtanDown ^ 2) 1 q11EdgeS003G020082F00AtanP1 q11EdgeS003G020082F00AtanP2 q11EdgeS003G020082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f2045f132548811a : q11EdgeS003G020082F00AtanP3 = N3.frac (2803413996234852120315176127837030810069152857497790093709126357689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G020082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F00AtanP3_exact : (q11EdgeS003G020082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G020082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G020082F00AtanP3 = N3.frac (2803413996234852120315176127837030810069152857497790093709126357689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2045f132548811a
  have hBridge2 : q11EdgeS003G020082F00AtanP2 = N3.frac (198819125012782579333162353415568903941322641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b329fe207a7b613b
  have hBridge3 : q11EdgeS003G020082F00AtanDown = N3.frac (118744783373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118744783373 : Int) * (118744783373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14100323578300697257129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F00AtanDown ^ 2) = (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) := pow_two q11EdgeS003G020082F00AtanDown
  have hBridge10 : (q11EdgeS003G020082F00AtanDown ^ 2) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (198819125012782579333162353415568903941322641 : Int) * (14100323578300697257129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2803413996234852120315176127837030810069152857497790093709126357689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F00AtanP2 * (q11EdgeS003G020082F00AtanDown ^ 2)) = N3.frac (2803413996234852120315176127837030810069152857497790093709126357689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2803413996234852120315176127837030810069152857497790093709126357689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2803413996234852120315176127837030810069152857497790093709126357689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F00AtanP2 * (q11EdgeS003G020082F00AtanDown ^ 2)) = q11EdgeS003G020082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F00AtanDown ^ 2) 2 q11EdgeS003G020082F00AtanP2 q11EdgeS003G020082F00AtanP3 q11EdgeS003G020082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e5dea12e53939745 : q11EdgeS003G020082F00AtanP4 = N3.frac (39529044470848467476688239512456931033363650075165422960283841938460790464953960459214881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G020082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F00AtanP4_exact : (q11EdgeS003G020082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G020082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G020082F00AtanP4 = N3.frac (39529044470848467476688239512456931033363650075165422960283841938460790464953960459214881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5dea12e53939745
  have hBridge2 : q11EdgeS003G020082F00AtanP3 = N3.frac (2803413996234852120315176127837030810069152857497790093709126357689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2045f132548811a
  have hBridge3 : q11EdgeS003G020082F00AtanDown = N3.frac (118744783373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118744783373 : Int) * (118744783373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14100323578300697257129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F00AtanDown ^ 2) = (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) := pow_two q11EdgeS003G020082F00AtanDown
  have hBridge10 : (q11EdgeS003G020082F00AtanDown ^ 2) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2803413996234852120315176127837030810069152857497790093709126357689 : Int) * (14100323578300697257129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (39529044470848467476688239512456931033363650075165422960283841938460790464953960459214881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F00AtanP3 * (q11EdgeS003G020082F00AtanDown ^ 2)) = N3.frac (39529044470848467476688239512456931033363650075165422960283841938460790464953960459214881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39529044470848467476688239512456931033363650075165422960283841938460790464953960459214881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (39529044470848467476688239512456931033363650075165422960283841938460790464953960459214881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F00AtanP3 * (q11EdgeS003G020082F00AtanDown ^ 2)) = q11EdgeS003G020082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F00AtanDown ^ 2) 3 q11EdgeS003G020082F00AtanP3 q11EdgeS003G020082F00AtanP4 q11EdgeS003G020082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_da09667b54179630 : q11EdgeS003G020082F00AtanP5 = N3.frac (557372317780001454876027746322441006729304979192474054781646811422402419595701249452472146444115653989520136649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G020082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F00AtanP5_exact : (q11EdgeS003G020082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G020082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G020082F00AtanP5 = N3.frac (557372317780001454876027746322441006729304979192474054781646811422402419595701249452472146444115653989520136649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_da09667b54179630
  have hBridge2 : q11EdgeS003G020082F00AtanP4 = N3.frac (39529044470848467476688239512456931033363650075165422960283841938460790464953960459214881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5dea12e53939745
  have hBridge3 : q11EdgeS003G020082F00AtanDown = N3.frac (118744783373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118744783373 : Int) * (118744783373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14100323578300697257129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F00AtanDown ^ 2) = (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) := pow_two q11EdgeS003G020082F00AtanDown
  have hBridge10 : (q11EdgeS003G020082F00AtanDown ^ 2) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39529044470848467476688239512456931033363650075165422960283841938460790464953960459214881 : Int) * (14100323578300697257129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (557372317780001454876027746322441006729304979192474054781646811422402419595701249452472146444115653989520136649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F00AtanP4 * (q11EdgeS003G020082F00AtanDown ^ 2)) = N3.frac (557372317780001454876027746322441006729304979192474054781646811422402419595701249452472146444115653989520136649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (557372317780001454876027746322441006729304979192474054781646811422402419595701249452472146444115653989520136649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (557372317780001454876027746322441006729304979192474054781646811422402419595701249452472146444115653989520136649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F00AtanP4 * (q11EdgeS003G020082F00AtanDown ^ 2)) = q11EdgeS003G020082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F00AtanDown ^ 2) 4 q11EdgeS003G020082F00AtanP4 q11EdgeS003G020082F00AtanP5 q11EdgeS003G020082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ca945ddb6b07463e : q11EdgeS003G020082F00AtanP6 = N3.frac (7859130034285463458218836894383368723753333089203856753418617542400158637633860669694832923723909402791337335534377341323267569420721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G020082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F00AtanP6_exact : (q11EdgeS003G020082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G020082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G020082F00AtanP6 = N3.frac (7859130034285463458218836894383368723753333089203856753418617542400158637633860669694832923723909402791337335534377341323267569420721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ca945ddb6b07463e
  have hBridge2 : q11EdgeS003G020082F00AtanP5 = N3.frac (557372317780001454876027746322441006729304979192474054781646811422402419595701249452472146444115653989520136649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_da09667b54179630
  have hBridge3 : q11EdgeS003G020082F00AtanDown = N3.frac (118744783373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118744783373 : Int) * (118744783373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14100323578300697257129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082F00AtanDown ^ 2) = (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanDown) := pow_two q11EdgeS003G020082F00AtanDown
  have hBridge10 : (q11EdgeS003G020082F00AtanDown ^ 2) = N3.frac (14100323578300697257129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (557372317780001454876027746322441006729304979192474054781646811422402419595701249452472146444115653989520136649 : Int) * (14100323578300697257129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7859130034285463458218836894383368723753333089203856753418617542400158637633860669694832923723909402791337335534377341323267569420721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082F00AtanP5 * (q11EdgeS003G020082F00AtanDown ^ 2)) = N3.frac (7859130034285463458218836894383368723753333089203856753418617542400158637633860669694832923723909402791337335534377341323267569420721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7859130034285463458218836894383368723753333089203856753418617542400158637633860669694832923723909402791337335534377341323267569420721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7859130034285463458218836894383368723753333089203856753418617542400158637633860669694832923723909402791337335534377341323267569420721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082F00AtanP5 * (q11EdgeS003G020082F00AtanDown ^ 2)) = q11EdgeS003G020082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082F00AtanDown ^ 2) 5 q11EdgeS003G020082F00AtanP5 q11EdgeS003G020082F00AtanP6 q11EdgeS003G020082F00AtanP5_exact hBridge19
def q11EdgeS003G020082F00AtanSeries : QI := ⟨((16633324344098737797209978583980096490820608844577983244529973697514313589229772170227382423664021624716726594924380845326016504452464688740817509624133813891227 : Rat) / (45045 * 2 ^ 520)), ((16633324344245824249364373209411521023375161423093075233875265401251444575019691130448271972424592976185128606076926536051643212583237949449950032132655985364837 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G020082F00AtanShifted : QI := ⟨((16633324344098737797209978583980096490820608844577983244529973697514313589229772170227382423664021624716726594924380845326016504452464688740817509624133813891227 : Rat) / (45045 * 2 ^ 520)), ((16633324344245824249364373209411521023375161423093075233875265401251444575019691130448271972424592976185128606076926536051643212583237949449950032132655985364837 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G020082F00AtanPositive : QI := ⟨((4315019111220857926160220762441909017569679412840304622454874553842148160469896050842455748171405369158550411012617521804644811357799577089043472593876370455496815336810061807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4315019111223663377609185008274979444874575803416698615508788547419619301640499859751269635395620683902318221046158891086375606054556824991624457136382402674905870908574687249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G020082F00AtanValue : QI := ⟨((1608822499221 : Rat) / 1099511627776), ((1608822499223 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9f513862617f61c5 : q11EdgeS003G020082F00AtanSeries.lo = N3.frac (16633324344098737797209978583980096490820608844577983244529973697514313589229772170227382423664021624716726594924380845326016504452464688740817509624133813891227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84a4420471fcb46b : q11EdgeS003G020082F00AtanSeries.hi = N3.frac (16633324344245824249364373209411521023375161423093075233875265401251444575019691130448271972424592976185128606076926536051643212583237949449950032132655985364837) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F00AtanSeries_exact : atser q11EdgeS003G020082F00AtanRatio = q11EdgeS003G020082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G020082F00AtanRatio q11EdgeS003G020082F00AtanDown q11EdgeS003G020082F00AtanUp q11EdgeS003G020082F00AtanH0 q11EdgeS003G020082F00AtanP6 q11EdgeS003G020082F00AtanSeries
    q11EdgeS003G020082F00AtanDown_exact q11EdgeS003G020082F00AtanUp_exact q11EdgeS003G020082F00AtanH0_exact q11EdgeS003G020082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F00AtanDown = N3.frac (118744783373) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G020082F00AtanUp = N3.frac (59372391687) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G020082F00AtanH0 = N3.frac (8912950841630825993859698634350672602248761620930950163820975358781585901597639741338625942371969790549868609434928967681453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f29ca33cf787993f
  have hBridge7 : q11EdgeS003G020082F00AtanP6 = N3.frac (7859130034285463458218836894383368723753333089203856753418617542400158637633860669694832923723909402791337335534377341323267569420721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ca945ddb6b07463e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (118744783373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118744783373 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G020082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (118744783373 : Int) * (8912950841630825993859698634350672602248761620930950163820975358781585901597639741338625942371969790549868609434928967681453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1058366416903650462679927342491034554670875391334962019793980580932090371106602625693350890564437534566144330580963384206976654554880969 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanH0) = N3.frac (1058366416903650462679927342491034554670875391334962019793980580932090371106602625693350890564437534566144330580963384206976654554880969) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (118744783373 : Int) * (7859130034285463458218836894383368723753333089203856753418617542400158637633860669694832923723909402791337335534377341323267569420721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (933230693421465421189103223451573199516073017164224855220816817257444479906667590512577641545023854495135153428996652589871088695379754242471933 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanP6) = N3.frac (933230693421465421189103223451573199516073017164224855220816817257444479906667590512577641545023854495135153428996652589871088695379754242471933) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (933230693421465421189103223451573199516073017164224855220816817257444479906667590512577641545023854495135153428996652589871088695379754242471933 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (933230693421465421189103223451573199516073017164224855220816817257444479906667590512577641545023854495135153428996652589871088695379754242471933 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanP6) / (13 : Rat)) = N3.frac (933230693421465421189103223451573199516073017164224855220816817257444479906667590512577641545023854495135153428996652589871088695379754242471933) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1058366416903650462679927342491034554670875391334962019793980580932090371106602625693350890564437534566144330580963384206976654554880969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (933230693421465421189103223451573199516073017164224855220816817257444479906667590512577641545023854495135153428996652589871088695379754242471933 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16633324344098737797209978583980096490820608844577983244529973697514313589229772170227382423664021624716726594924380845326016504452464688740817509624133813891227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanH0) - ((q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanP6) / (13 : Rat))) = N3.frac (16633324344098737797209978583980096490820608844577983244529973697514313589229772170227382423664021624716726594924380845326016504452464688740817509624133813891227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1058366416903650462679927342491034554670875391334962019793980580932090371106602625693350890564437534566144330580963384206976654554880969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (933230693421465421189103223451573199516073017164224855220816817257444479906667590512577641545023854495135153428996652589871088695379754242471933 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16633324344105205085915389339348936976159128246850629630538921775760993849773366260473135630066273787772633610236032131939279451254912495385476491321034144386917 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanH0) + ((q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanP6) / (13 : Rat))) = N3.frac (16633324344105205085915389339348936976159128246850629630538921775760993849773366260473135630066273787772633610236032131939279451254912495385476491321034144386917) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((59372391687 : Int) * 1099511627776 - (118744783373 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G020082F00AtanUp - q11EdgeS003G020082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((16633324344105205085915389339348936976159128246850629630538921775760993849773366260473135630066273787772633610236032131939279451254912495385476491321034144386917 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16633324344245824249364373209411521023375161423093075233875265401251444575019691130448271972424592976185128606076926536051643212583237949449950032132655985364837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanH0) + ((q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G020082F00AtanUp - q11EdgeS003G020082F00AtanDown)) = N3.frac (16633324344245824249364373209411521023375161423093075233875265401251444575019691130448271972424592976185128606076926536051643212583237949449950032132655985364837) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G020082F00AtanSeries.lo = N3.frac (16633324344098737797209978583980096490820608844577983244529973697514313589229772170227382423664021624716726594924380845326016504452464688740817509624133813891227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f513862617f61c5
  have hBridge52 : q11EdgeS003G020082F00AtanSeries.hi = N3.frac (16633324344245824249364373209411521023375161423093075233875265401251444575019691130448271972424592976185128606076926536051643212583237949449950032132655985364837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84a4420471fcb46b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (16633324344098737797209978583980096490820608844577983244529973697514313589229772170227382423664021624716726594924380845326016504452464688740817509624133813891227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16633324344098737797209978583980096490820608844577983244529973697514313589229772170227382423664021624716726594924380845326016504452464688740817509624133813891227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanH0) - ((q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanP6) / (13 : Rat))) = q11EdgeS003G020082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (16633324344245824249364373209411521023375161423093075233875265401251444575019691130448271972424592976185128606076926536051643212583237949449950032132655985364837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16633324344245824249364373209411521023375161423093075233875265401251444575019691130448271972424592976185128606076926536051643212583237949449950032132655985364837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanH0) + ((q11EdgeS003G020082F00AtanDown * q11EdgeS003G020082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G020082F00AtanUp - q11EdgeS003G020082F00AtanDown)) = q11EdgeS003G020082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_16d1f934f9e42274 : q11EdgeS003G020082F00AtanShifted.lo = N3.frac (16633324344098737797209978583980096490820608844577983244529973697514313589229772170227382423664021624716726594924380845326016504452464688740817509624133813891227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b128442ad3a40f00 : q11EdgeS003G020082F00AtanShifted.hi = N3.frac (16633324344245824249364373209411521023375161423093075233875265401251444575019691130448271972424592976185128606076926536051643212583237949449950032132655985364837) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F00AtanShifted_exact : atanS q11EdgeS003G020082F00AtanReduced = q11EdgeS003G020082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G020082F00AtanReduced q11EdgeS003G020082F00AtanRatio q11EdgeS003G020082F00AtanIndex q11EdgeS003G020082F00AtanSeries q11EdgeS003G020082F00AtanShifted
    q11EdgeS003G020082F00AtanIndex_exact q11EdgeS003G020082F00AtanRatio_exact q11EdgeS003G020082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F00AtanSeries.lo = N3.frac (16633324344098737797209978583980096490820608844577983244529973697514313589229772170227382423664021624716726594924380845326016504452464688740817509624133813891227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f513862617f61c5
  have hBridge5 : q11EdgeS003G020082F00AtanSeries.hi = N3.frac (16633324344245824249364373209411521023375161423093075233875265401251444575019691130448271972424592976185128606076926536051643212583237949449950032132655985364837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84a4420471fcb46b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16633324344098737797209978583980096490820608844577983244529973697514313589229772170227382423664021624716726594924380845326016504452464688740817509624133813891227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16633324344098737797209978583980096490820608844577983244529973697514313589229772170227382423664021624716726594924380845326016504452464688740817509624133813891227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G020082F00AtanSeries.lo) = N3.frac (16633324344098737797209978583980096490820608844577983244529973697514313589229772170227382423664021624716726594924380845326016504452464688740817509624133813891227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16633324344245824249364373209411521023375161423093075233875265401251444575019691130448271972424592976185128606076926536051643212583237949449950032132655985364837 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16633324344245824249364373209411521023375161423093075233875265401251444575019691130448271972424592976185128606076926536051643212583237949449950032132655985364837 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G020082F00AtanSeries.hi) = N3.frac (16633324344245824249364373209411521023375161423093075233875265401251444575019691130448271972424592976185128606076926536051643212583237949449950032132655985364837) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G020082F00AtanShifted.lo = N3.frac (16633324344098737797209978583980096490820608844577983244529973697514313589229772170227382423664021624716726594924380845326016504452464688740817509624133813891227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16d1f934f9e42274
  have hBridge17 : q11EdgeS003G020082F00AtanShifted.hi = N3.frac (16633324344245824249364373209411521023375161423093075233875265401251444575019691130448271972424592976185128606076926536051643212583237949449950032132655985364837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b128442ad3a40f00
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (16633324344098737797209978583980096490820608844577983244529973697514313589229772170227382423664021624716726594924380845326016504452464688740817509624133813891227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16633324344098737797209978583980096490820608844577983244529973697514313589229772170227382423664021624716726594924380845326016504452464688740817509624133813891227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G020082F00AtanSeries.lo) = q11EdgeS003G020082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (16633324344245824249364373209411521023375161423093075233875265401251444575019691130448271972424592976185128606076926536051643212583237949449950032132655985364837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16633324344245824249364373209411521023375161423093075233875265401251444575019691130448271972424592976185128606076926536051643212583237949449950032132655985364837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G020082F00AtanSeries.hi) = q11EdgeS003G020082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G020082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d742fece211acfdd : q11EdgeS003G020082F00AtanPositive.lo = N3.frac (4315019111220857926160220762441909017569679412840304622454874553842148160469896050842455748171405369158550411012617521804644811357799577089043472593876370455496815336810061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c48a5634675ebd59 : q11EdgeS003G020082F00AtanPositive.hi = N3.frac (4315019111223663377609185008274979444874575803416698615508788547419619301640499859751269635395620683902318221046158891086375606054556824991624457136382402674905870908574687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082F00AtanPositive_exact : atanP q11EdgeS003G020082F00AtanMagnitude = q11EdgeS003G020082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G020082F00AtanMagnitude q11EdgeS003G020082F00AtanReduced q11EdgeS003G020082F00AtanShifted q11EdgeS003G020082F00AtanPositive
    q11EdgeS003G020082F00AtanReduced_exact q11EdgeS003G020082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F00AtanMagnitude = N3.frac (3641252200544256949269) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (1 : Int) * 393247049725000000000 < (3641252200544256949269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3248005150819256949268 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G020082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G020082F00AtanShifted.lo = N3.frac (16633324344098737797209978583980096490820608844577983244529973697514313589229772170227382423664021624716726594924380845326016504452464688740817509624133813891227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16d1f934f9e42274
  have hBridge24 : q11EdgeS003G020082F00AtanShifted.hi = N3.frac (16633324344245824249364373209411521023375161423093075233875265401251444575019691130448271972424592976185128606076926536051643212583237949449950032132655985364837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b128442ad3a40f00
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16633324344245824249364373209411521023375161423093075233875265401251444575019691130448271972424592976185128606076926536051643212583237949449950032132655985364837 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4315019111220857926160220762441909017569679412840304622454874553842148160469896050842455748171405369158550411012617521804644811357799577089043472593876370455496815336810061807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082F00AtanShifted.hi) = N3.frac (4315019111220857926160220762441909017569679412840304622454874553842148160469896050842455748171405369158550411012617521804644811357799577089043472593876370455496815336810061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16633324344098737797209978583980096490820608844577983244529973697514313589229772170227382423664021624716726594924380845326016504452464688740817509624133813891227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4315019111223663377609185008274979444874575803416698615508788547419619301640499859751269635395620683902318221046158891086375606054556824991624457136382402674905870908574687249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082F00AtanShifted.lo) = N3.frac (4315019111223663377609185008274979444874575803416698615508788547419619301640499859751269635395620683902318221046158891086375606054556824991624457136382402674905870908574687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G020082F00AtanPositive.lo = N3.frac (4315019111220857926160220762441909017569679412840304622454874553842148160469896050842455748171405369158550411012617521804644811357799577089043472593876370455496815336810061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d742fece211acfdd
  have hBridge46 : q11EdgeS003G020082F00AtanPositive.hi = N3.frac (4315019111223663377609185008274979444874575803416698615508788547419619301640499859751269635395620683902318221046158891086375606054556824991624457136382402674905870908574687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c48a5634675ebd59
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4315019111220857926160220762441909017569679412840304622454874553842148160469896050842455748171405369158550411012617521804644811357799577089043472593876370455496815336810061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4315019111220857926160220762441909017569679412840304622454874553842148160469896050842455748171405369158550411012617521804644811357799577089043472593876370455496815336810061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082F00AtanShifted.hi) = q11EdgeS003G020082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4315019111223663377609185008274979444874575803416698615508788547419619301640499859751269635395620683902318221046158891086375606054556824991624457136382402674905870908574687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4315019111223663377609185008274979444874575803416698615508788547419619301640499859751269635395620683902318221046158891086375606054556824991624457136382402674905870908574687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082F00AtanShifted.lo) = q11EdgeS003G020082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G020082F00AtanValue_exact : atanI q11EdgeS003G020082F00AtanArgument = q11EdgeS003G020082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G020082F00AtanArgument q11EdgeS003G020082F00AtanMagnitude q11EdgeS003G020082F00AtanPositive q11EdgeS003G020082F00AtanValue
    q11EdgeS003G020082F00AtanMagnitude_exact q11EdgeS003G020082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F00AtanArgument = N3.frac (3641252200544256949269) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (0 : Int) * 393247049725000000000 ≤ (3641252200544256949269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3641252200544256949269 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G020082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082F00AtanPositive.lo = N3.frac (4315019111220857926160220762441909017569679412840304622454874553842148160469896050842455748171405369158550411012617521804644811357799577089043472593876370455496815336810061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d742fece211acfdd
  have hBridge10 : q11EdgeS003G020082F00AtanPositive.hi = N3.frac (4315019111223663377609185008274979444874575803416698615508788547419619301640499859751269635395620683902318221046158891086375606054556824991624457136382402674905870908574687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c48a5634675ebd59
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1608822499221 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4315019111220857926160220762441909017569679412840304622454874553842148160469896050842455748171405369158550411012617521804644811357799577089043472593876370455496815336810061807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 326989451169235708428630807493699052811228401644849813202441432357858228792084442086535764609798533634377301787497229762650620149397223816096606046523111360112748749737951232 rfl
  have hInt13 : (4315019111220857926160220762441909017569679412840304622454874553842148160469896050842455748171405369158550411012617521804644811357799577089043472593876370455496815336810061807 : Int) * 1099511627776 < ((1608822499221 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2622008147484398502266251790378285023420744417635347255643055761159948708388886864407802261566608521542856511943021638209553206272790926785647064458745727039887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G020082F00AtanPositive.lo) = N3.frac (1608822499221) 1099511627776 := root129_rdn_cert (1608822499221 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1608822499223 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4315019111223663377609185008274979444874575803416698615508788547419619301640499859751269635395620683902318221046158891086375606054556824991624457136382402674905870908574687249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 462618341812817222877238907676222034257281765382065150627048228994935345726720630923268736661708639826959584848728377448076743819989259209855083402806945465878453218101428223 rfl
  have hInt17 : (4315019111223663377609185008274979444874575803416698615508788547419619301640499859751269635395620683902318221046158891086375606054556824991624457136382402674905870908574687249 : Int) * 1099511627776 ≤ (1608822499223 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2486379256840816987817643690195762041974691053898131918218448964522871591454250675571069289514698415350274228881790490524127082602198891391888587102461892934121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G020082F00AtanPositive.hi) = N3.frac (1608822499223) 1099511627776 := root129_rup_cert (1608822499223 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G020082F00AtanValue.lo = N3.frac (1608822499221) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G020082F00AtanValue.hi = N3.frac (1608822499223) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1608822499221 : Int) * 1099511627776 = (1608822499221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G020082F00AtanPositive.lo) = q11EdgeS003G020082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1608822499223 : Int) * 1099511627776 = (1608822499223 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G020082F00AtanPositive.hi) = q11EdgeS003G020082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G020082F00 : EV := ⟨⟨((336845669141 : Rat) / 549755813888), ((673691338287 : Rat) / 1099511627776)⟩, ⟨((4536709615 : Rat) / 4294967296), ((1161397661441 : Rat) / 1099511627776)⟩, ⟨((1608822499221 : Rat) / 1099511627776), ((1608822499223 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G020082F00AtU_exact : edge q11EdgeS003G020082F00U q11EdgeS003G020082Y = q11EdgeS003G020082F00 := by
  refine q11Edge082_exact q11EdgeS003G020082F00U q11EdgeS003G020082Y q11EdgeS003G020082F00LogArgument q11EdgeS003G020082F00AtanArgument q11EdgeS003G020082F00LogValue q11EdgeS003G020082F00AtanValue q11EdgeS003G020082F00
    q11EdgeS003G020082F00LogArgument_exact q11EdgeS003G020082F00AtanArgument_exact q11EdgeS003G020082F00LogValue_exact q11EdgeS003G020082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082F00U = N3.frac (3641252200544256949269) (1273591196524462405000) := rfl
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
  have hInt18 : (0 : Int) * 1273591196524462405000 ≤ (3641252200544256949269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3641252200544256949269 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G020082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254718239304892481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254718239304892480 rfl
  have hInt22 : (0 : Int) * 254718239304892481 ≤ (78649409945000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78649409945000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G020082F00LogValue.lo = N3.frac (4536709615) (2147483648) := rfl
  have hBridge25 : q11EdgeS003G020082F00LogValue.hi = N3.frac (1161397661441) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4536709615 : Int) * (4294967296 : Int) = (4536709615 : Int) * 2 * 2147483648 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F00LogValue.lo) = N3.frac (4536709615) (4294967296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1161397661441 : Int) * (1099511627776 : Int) = (1161397661441 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F00LogValue.hi) = N3.frac (1161397661441) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G020082F00AtanValue.lo = N3.frac (1608822499221) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G020082F00AtanValue.hi = N3.frac (1608822499223) (1099511627776) := rfl
  have hInt38 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4536709615 : Int) * 1 - (1 : Int) * 4294967296) * (4294967296 : Int) = (241742319 : Int) * 4294967296 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F00LogValue.lo) - (1 : Rat)) = N3.frac (241742319) (4294967296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5470032537546074893456506880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3641252200544256949269 : Int) * (241742319 : Int) * (5470032537546074893456506880000 : Int) = (880244751023421737048153414811 : Int) * 1273591196524462405000 * 4294967296 := rfl
  have hBridge47 : (q11EdgeS003G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F00LogValue.lo) - (1 : Rat))) = N3.frac (880244751023421737048153414811) (5470032537546074893456506880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (78649409945000000 : Int) * (1608822499221 : Int) * (4376026030036859914765205504 : Int) = (1977077191718310502388203125 : Int) * 254718239304892481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G020082Y * q11EdgeS003G020082F00AtanValue.lo) = N3.frac (1977077191718310502388203125) (4376026030036859914765205504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5470032537546074893456506880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5470032537546074893456506880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((880244751023421737048153414811 : Int) * 4376026030036859914765205504 + (1977077191718310502388203125 : Int) * 5470032537546074893456506880000) * (5470032537546074893456506880000 : Int) = (3351591240671309865033407321061 : Int) * 5470032537546074893456506880000 * 4376026030036859914765205504 := rfl
  have hBridge57 : ((q11EdgeS003G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F00AtanValue.lo)) = N3.frac (3351591240671309865033407321061) (5470032537546074893456506880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1161397661441 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (61886033665 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F00LogValue.hi) - (1 : Rat)) = N3.frac (61886033665) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (280065665922359034544973152256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3641252200544256949269 : Int) * (61886033665 : Int) * (280065665922359034544973152256000 : Int) = (45068531253127443376974306228177 : Int) * 1273591196524462405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F00LogValue.hi) - (1 : Rat))) = N3.frac (45068531253127443376974306228177) (280065665922359034544973152256000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (78649409945000000 : Int) * (1608822499223 : Int) * (4376026030036859914765205504 : Int) = (1977077191720768296448984375 : Int) * 254718239304892481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G020082Y * q11EdgeS003G020082F00AtanValue.hi) = N3.frac (1977077191720768296448984375) (4376026030036859914765205504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (280065665922359034544973152256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (280065665922359034544973152256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((45068531253127443376974306228177 : Int) * 4376026030036859914765205504 + (1977077191720768296448984375 : Int) * 280065665922359034544973152256000) * (280065665922359034544973152256000 : Int) = (171601471523256614349709306228177 : Int) * 280065665922359034544973152256000 * 4376026030036859914765205504 := rfl
  have hBridge77 : ((q11EdgeS003G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F00AtanValue.hi)) = N3.frac (171601471523256614349709306228177) (280065665922359034544973152256000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5470032537546074893456506880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (673691338282 : Int) * 5470032537546074893456506880000 ≤ (3351591240671309865033407321061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4795677476053863451275177230336 rfl
  have hInt80 : (3351591240671309865033407321061 : Int) * 1099511627776 < ((673691338282 : Int)+1) * 5470032537546074893456506880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 674355061492211442181329649663 rfl
  have hBridge81 : (rdn ((q11EdgeS003G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F00AtanValue.lo))) = N3.frac (673691338282) 1099511627776 := root129_rdn_cert (673691338282 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (280065665922359034544973152256000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((673691338287 : Int)-1) * 280065665922359034544973152256000 < (171601471523256614349709306228177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98947731421691006073868073828351 rfl
  have hInt84 : (171601471523256614349709306228177 : Int) * 1099511627776 ≤ (673691338287 : Int) * 280065665922359034544973152256000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181117934500668028471105078427648 rfl
  have hBridge85 : (rup ((q11EdgeS003G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F00AtanValue.hi))) = N3.frac (673691338287) 1099511627776 := root129_rup_cert (673691338287 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G020082F00.g.lo = N3.frac (336845669141) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (673691338282 : Int) * 549755813888 = (336845669141 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F00AtanValue.lo))) = q11EdgeS003G020082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G020082F00.g.hi = N3.frac (673691338287) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (673691338287 : Int) * 1099511627776 = (673691338287 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082F00AtanValue.hi))) = q11EdgeS003G020082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G020082F00.l.lo = N3.frac (4536709615) (4294967296) := rfl
  have hInt97 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4536709615 : Int) * 4294967296 = (4536709615 : Int) * 4294967296 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F00LogValue.lo) = q11EdgeS003G020082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G020082F00.l.hi = N3.frac (1161397661441) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1161397661441 : Int) * 1099511627776 = (1161397661441 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082F00LogValue.hi) = q11EdgeS003G020082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G020082F00.a.lo = N3.frac (1608822499221) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1608822499221 : Int) * 1099511627776 = (1608822499221 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G020082F00AtanValue.lo = q11EdgeS003G020082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G020082F00.a.hi = N3.frac (1608822499223) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1608822499223 : Int) * 1099511627776 = (1608822499223 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G020082F00AtanValue.hi = q11EdgeS003G020082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G020082F00_exact : edge (q11EdgeS003G020082X + frequencyEdge 0) q11EdgeS003G020082Y = q11EdgeS003G020082F00 := by
  rw [q11EdgeS003G020082F00U_exact]
  exact q11EdgeS003G020082F00AtU_exact

end Li2Lean.P0.Q11Data
end
