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
def q11EdgeS003G020082E0U : Rat := ((3004456602282025746769 : Rat) / 1273591196524462405000)
def q11EdgeS003G020082E0LogArgument : Rat := ((9181402717113471260283367959716612113939361 : Rat) / 1622034535864611819557033574258384025000000)
def q11EdgeS003G020082E0AtanArgument : Rat := ((3004456602282025746769 : Rat) / 393247049725000000000)
theorem q11EdgeS003G020082E0U_exact : q11EdgeS003G020082X = q11EdgeS003G020082E0U := by
  have hBridge1 : q11EdgeS003G020082X = N3.frac (3004456602282025746769) (1273591196524462405000) := rfl
  have hBridge2 : q11EdgeS003G020082E0U = N3.frac (3004456602282025746769) (1273591196524462405000) := rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3004456602282025746769 : Int) * 1273591196524462405000 = (3004456602282025746769 : Int) * 1273591196524462405000 := rfl
  have hBridge6 : q11EdgeS003G020082X = q11EdgeS003G020082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G020082E0LogArgument_exact : q11EdgeS003G020082E0U ^ 2 + q11EdgeS003G020082Y ^ 2 = q11EdgeS003G020082E0LogArgument := by
  have hBridge1 : q11EdgeS003G020082E0U = N3.frac (3004456602282025746769) (1273591196524462405000) := rfl
  have hInt2 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3004456602282025746769 : Int) * (3004456602282025746769 : Int) * (1622034535864611819557033574258384025000000 : Int) = (9026759474996054637707742959716612113939361 : Int) * 1273591196524462405000 * 1273591196524462405000 := rfl
  have hBridge6 : (q11EdgeS003G020082E0U * q11EdgeS003G020082E0U) = N3.frac (9026759474996054637707742959716612113939361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E0U ^ 2) = (q11EdgeS003G020082E0U * q11EdgeS003G020082E0U) := pow_two q11EdgeS003G020082E0U
  have hBridge8 : (q11EdgeS003G020082E0U ^ 2) = N3.frac (9026759474996054637707742959716612113939361) (1622034535864611819557033574258384025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9026759474996054637707742959716612113939361 : Int) * 64881381434584472782281342970335361 + (6185729684696664903025000000000000 : Int) * 1622034535864611819557033574258384025000000) * (1622034535864611819557033574258384025000000 : Int) = (9181402717113471260283367959716612113939361 : Int) * 1622034535864611819557033574258384025000000 * 64881381434584472782281342970335361 := rfl
  have hBridge21 : ((q11EdgeS003G020082E0U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = N3.frac (9181402717113471260283367959716612113939361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G020082E0LogArgument = N3.frac (9181402717113471260283367959716612113939361) (1622034535864611819557033574258384025000000) := rfl
  have hInt23 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9181402717113471260283367959716612113939361 : Int) * 1622034535864611819557033574258384025000000 = (9181402717113471260283367959716612113939361 : Int) * 1622034535864611819557033574258384025000000 := rfl
  have hBridge26 : ((q11EdgeS003G020082E0U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = q11EdgeS003G020082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G020082E0AtanArgument_exact : q11EdgeS003G020082E0U / q11EdgeS003G020082Y = q11EdgeS003G020082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G020082E0U = N3.frac (3004456602282025746769) (1273591196524462405000) := rfl
  have hBridge2 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78649409945000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3004456602282025746769 : Int) * 254718239304892481 * (393247049725000000000 : Int) = (3004456602282025746769 : Int) * 1273591196524462405000 * (78649409945000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G020082E0U / q11EdgeS003G020082Y) = N3.frac (3004456602282025746769) (393247049725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G020082E0AtanArgument = N3.frac (3004456602282025746769) (393247049725000000000) := rfl
  have hInt10 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3004456602282025746769 : Int) * 393247049725000000000 = (3004456602282025746769 : Int) * 393247049725000000000 := rfl
  have hBridge13 : (q11EdgeS003G020082E0U / q11EdgeS003G020082Y) = q11EdgeS003G020082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G020082E0LogK : Int := 3
def q11EdgeS003G020082E0LogDown : Rat := ((388981354263 : Rat) / 549755813888)
def q11EdgeS003G020082E0LogUp : Rat := ((777962708527 : Rat) / 1099511627776)
def q11EdgeS003G020082E0LogY : Rat := ((-160774459625 : Rat) / 938737168151)
theorem q11EdgeS003G020082E0LogK_exact : logRed q11EdgeS003G020082E0LogArgument = q11EdgeS003G020082E0LogK := by
  have hBridge1 : q11EdgeS003G020082E0LogArgument = N3.frac (9181402717113471260283367959716612113939361) (1622034535864611819557033574258384025000000) := rfl
  have hInt2 : (1622034535864611819557033574258384025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-803521667227399570504604382298375926025759 : Int) * 9181402717113471260283367959716612113939361 + (4548273082735998727557452159468715737602650 : Int) * 1622034535864611819557033574258384025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G020082E0LogArgument.num = (9181402717113471260283367959716612113939361 : Int) ∧ q11EdgeS003G020082E0LogArgument.den = (1622034535864611819557033574258384025000000 : Nat) := N3.canonical hInt2 (-803521667227399570504604382298375926025759) (4548273082735998727557452159468715737602650) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9181402717113471260283367959716612113939361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9181402717113471260283367959716612113939361 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9181402717113471260283367959716612113939361 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1622034535864611819557033574258384025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1622034535864611819557033574258384025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1622034535864611819557033574258384025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6488138143458447278228134297033536100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9181402717113471260283367959716612113939361 : Int) * 1 * (6488138143458447278228134297033536100000000 : Int) = (9181402717113471260283367959716612113939361 : Int) * 1622034535864611819557033574258384025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G020082E0LogArgument / pow2z (2 : Int)) = N3.frac (9181402717113471260283367959716612113939361) (6488138143458447278228134297033536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6488138143458447278228134297033536100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6488138143458447278228134297033536099999999 rfl
  have hInt41 : (4 : Int) * 6488138143458447278228134297033536100000000 < (9181402717113471260283367959716612113939361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1591655577506624667937566691015691941818082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G020082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G020082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G020082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9181402717113471260283367959716612113939361 : Int) - (Nat.log2 1622034535864611819557033574258384025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G020082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G020082E0LogDown_exact : rdn (q11EdgeS003G020082E0LogArgument / pow2z q11EdgeS003G020082E0LogK) = q11EdgeS003G020082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G020082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G020082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082E0LogArgument = N3.frac (9181402717113471260283367959716612113939361) (1622034535864611819557033574258384025000000) := rfl
  have hInt10 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12976276286916894556456268594067072200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9181402717113471260283367959716612113939361 : Int) * 1 * (12976276286916894556456268594067072200000000 : Int) = (9181402717113471260283367959716612113939361 : Int) * 1622034535864611819557033574258384025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082E0LogArgument / pow2z q11EdgeS003G020082E0LogK) = N3.frac (9181402717113471260283367959716612113939361) (12976276286916894556456268594067072200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12976276286916894556456268594067072200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (777962708526 : Int) * 12976276286916894556456268594067072200000000 ≤ (9181402717113471260283367959716612113939361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8848450482495948695806678242669615667291136 rfl
  have hInt18 : (9181402717113471260283367959716612113939361 : Int) * 1099511627776 < ((777962708526 : Int)+1) * 12976276286916894556456268594067072200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4127825804420945860649590351397456532708863 rfl
  have hBridge19 : (rdn (q11EdgeS003G020082E0LogArgument / pow2z q11EdgeS003G020082E0LogK)) = N3.frac (777962708526) 1099511627776 := root129_rdn_cert (777962708526 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082E0LogDown = N3.frac (388981354263) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (777962708526 : Int) * 549755813888 = (388981354263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G020082E0LogArgument / pow2z q11EdgeS003G020082E0LogK)) = q11EdgeS003G020082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082E0LogUp_exact : rup (q11EdgeS003G020082E0LogArgument / pow2z q11EdgeS003G020082E0LogK) = q11EdgeS003G020082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G020082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G020082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082E0LogArgument = N3.frac (9181402717113471260283367959716612113939361) (1622034535864611819557033574258384025000000) := rfl
  have hInt10 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12976276286916894556456268594067072200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9181402717113471260283367959716612113939361 : Int) * 1 * (12976276286916894556456268594067072200000000 : Int) = (9181402717113471260283367959716612113939361 : Int) * 1622034535864611819557033574258384025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082E0LogArgument / pow2z q11EdgeS003G020082E0LogK) = N3.frac (9181402717113471260283367959716612113939361) (12976276286916894556456268594067072200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12976276286916894556456268594067072200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((777962708527 : Int)-1) * 12976276286916894556456268594067072200000000 < (9181402717113471260283367959716612113939361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8848450482495948695806678242669615667291135 rfl
  have hInt18 : (9181402717113471260283367959716612113939361 : Int) * 1099511627776 ≤ (777962708527 : Int) * 12976276286916894556456268594067072200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4127825804420945860649590351397456532708864 rfl
  have hBridge19 : (rup (q11EdgeS003G020082E0LogArgument / pow2z q11EdgeS003G020082E0LogK)) = N3.frac (777962708527) 1099511627776 := root129_rup_cert (777962708527 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082E0LogUp = N3.frac (777962708527) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (777962708527 : Int) * 1099511627776 = (777962708527 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G020082E0LogArgument / pow2z q11EdgeS003G020082E0LogK)) = q11EdgeS003G020082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082E0LogY_exact : logCoordinate q11EdgeS003G020082E0LogDown = q11EdgeS003G020082E0LogY := by
  have hBridge1 : q11EdgeS003G020082E0LogDown = N3.frac (388981354263) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((388981354263 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-160774459625 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G020082E0LogDown - (1 : Rat)) = N3.frac (-160774459625) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((388981354263 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (938737168151 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G020082E0LogDown + (1 : Rat)) = N3.frac (938737168151) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-160774459625 : Int) * 549755813888 * (938737168151 : Int) = (-160774459625 : Int) * 549755813888 * (938737168151 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G020082E0LogDown - (1 : Rat)) / (q11EdgeS003G020082E0LogDown + (1 : Rat))) = N3.frac (-160774459625) (938737168151) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G020082E0LogDown = ((q11EdgeS003G020082E0LogDown - (1 : Rat)) / (q11EdgeS003G020082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G020082E0LogDown = N3.frac (-160774459625) (938737168151) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G020082E0LogY = N3.frac (-160774459625) (938737168151) := rfl
  have hInt23 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-160774459625 : Int) * 938737168151 = (-160774459625 : Int) * 938737168151 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G020082E0LogDown = q11EdgeS003G020082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G020082E0LogH0 : Rat := ((371941483890125728606191911195707960086179697121981175592318440285351974079630706513371476001913226625363600179271768427068 : Rat) / 368275959989273270724941784485149542113803506035377620123960951548366690599234697292522269972338184853527667352477568442693)
def q11EdgeS003G020082E0LogH1 : Rat := ((141808393973535922891166202402974962507880553727931930578864097868129469051412779632809464390071431 : Rat) / 417912482490427642983167037790264274524902266614535290477868068391444249801514331101275214938914293)
def q11EdgeS003G020082E0LogH2 : Rat := ((484407263198211140795549434282835883139490868264769690312566451419793852768 : Rat) / 2371195271969408826327850614416097498720211890192786007178456706035816529465)
def q11EdgeS003G020082E0LogH3 : Rat := ((78675649054923818315634239138305782406393847489999 : Rat) / 538157365800995384450179503980366669072464545617493)
def q11EdgeS003G020082E0LogH4 : Rat := ((9926138021359144132612436 : Rat) / 87241519615947726027121299)
def q11EdgeS003G020082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082E0LogP1 : Rat := ((25848426867710755140625 : Rat) / 881227470868158848758801)
def q11EdgeS003G020082E0LogP2 : Rat := ((668141171535391240235084399213674863525390625 : Rat) / 776561855412691752453361477605146708618274957601)
def q11EdgeS003G020082E0LogP3 : Rat := ((17270398209739147347780996228764987586374124484967938571929931640625 : Rat) / 684327639818011205289422976743462481593134744644382686054388659750596401)
def q11EdgeS003G020082E0LogP4 : Rat := ((446412625100685101674266991669374261112832855872877521198453899939313058912754058837890625 : Rat) / 603048315282002370827080862612213960353394324119098543258106880795734848198433378212518347675201)
def q11EdgeS003G020082E0LogP5 : Rat := ((11539064092737837430353962434222254890634983916687833041014525245755077861708331955582064249552786350250244140625 : Rat) / 531422741687263016919107914119984909255127714336764242603118256202549337084032752225861861431945432689073113062738194001)
def q11EdgeS003G020082E0LogP6 : Rat := ((298266654322961145744154373588728872777873071049524535218620241356918132585972821288328409953284346759937958573573268949985504150390625 : Rat) / 468304318618889675251652606673465678432400817170344365194790608696551070432802182711921309614538656676276779627929612266092316964627475194152801)
theorem q11EdgeS003G020082E0LogH6_exact : hsum (q11EdgeS003G020082E0LogY ^ 2) 6 0 = q11EdgeS003G020082E0LogH6 := by
  have hBridge1 : q11EdgeS003G020082E0LogY = N3.frac (-160774459625) (938737168151) := rfl
  have hInt2 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160774459625 : Int) * (-160774459625 : Int) * (881227470868158848758801 : Int) = (25848426867710755140625 : Int) * 938737168151 * 938737168151 := rfl
  have hBridge6 : (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) = N3.frac (25848426867710755140625) (881227470868158848758801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E0LogY ^ 2) = (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) := pow_two q11EdgeS003G020082E0LogY
  have hBridge8 : (q11EdgeS003G020082E0LogY ^ 2) = N3.frac (25848426867710755140625) (881227470868158848758801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G020082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G020082E0LogH5_exact : hsum (q11EdgeS003G020082E0LogY ^ 2) 5 1 = q11EdgeS003G020082E0LogH5 := by
  have hBridge1 : q11EdgeS003G020082E0LogY = N3.frac (-160774459625) (938737168151) := rfl
  have hInt2 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160774459625 : Int) * (-160774459625 : Int) * (881227470868158848758801 : Int) = (25848426867710755140625 : Int) * 938737168151 * 938737168151 := rfl
  have hBridge6 : (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) = N3.frac (25848426867710755140625) (881227470868158848758801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E0LogY ^ 2) = (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) := pow_two q11EdgeS003G020082E0LogY
  have hBridge8 : (q11EdgeS003G020082E0LogY ^ 2) = N3.frac (25848426867710755140625) (881227470868158848758801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25848426867710755140625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 881227470868158848758801 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G020082E0LogY ^ 2) * q11EdgeS003G020082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082E0LogY ^ 2) * q11EdgeS003G020082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082E0LogY ^ 2) * q11EdgeS003G020082E0LogH6)) = q11EdgeS003G020082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082E0LogY ^ 2) 5 0 q11EdgeS003G020082E0LogH6 q11EdgeS003G020082E0LogH5 q11EdgeS003G020082E0LogH6_exact hBridge32
theorem q11EdgeS003G020082E0LogH4_exact : hsum (q11EdgeS003G020082E0LogY ^ 2) 4 2 = q11EdgeS003G020082E0LogH4 := by
  have hBridge1 : q11EdgeS003G020082E0LogY = N3.frac (-160774459625) (938737168151) := rfl
  have hInt2 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160774459625 : Int) * (-160774459625 : Int) * (881227470868158848758801 : Int) = (25848426867710755140625 : Int) * 938737168151 * 938737168151 := rfl
  have hBridge6 : (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) = N3.frac (25848426867710755140625) (881227470868158848758801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E0LogY ^ 2) = (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) := pow_two q11EdgeS003G020082E0LogY
  have hBridge8 : (q11EdgeS003G020082E0LogY ^ 2) = N3.frac (25848426867710755140625) (881227470868158848758801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082E0LogH4 = N3.frac (9926138021359144132612436) (87241519615947726027121299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9693502179549747336346811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25848426867710755140625 : Int) * (1 : Int) * (9693502179549747336346811 : Int) = (25848426867710755140625 : Int) * 881227470868158848758801 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G020082E0LogY ^ 2) * q11EdgeS003G020082E0LogH5) = N3.frac (25848426867710755140625) (9693502179549747336346811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9693502179549747336346811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (87241519615947726027121299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9693502179549747336346811 + (25848426867710755140625 : Int) * 9) * (87241519615947726027121299 : Int) = (9926138021359144132612436 : Int) * 9 * 9693502179549747336346811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082E0LogY ^ 2) * q11EdgeS003G020082E0LogH5)) = N3.frac (9926138021359144132612436) (87241519615947726027121299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87241519615947726027121299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87241519615947726027121299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9926138021359144132612436 : Int) * 87241519615947726027121299 = (9926138021359144132612436 : Int) * 87241519615947726027121299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082E0LogY ^ 2) * q11EdgeS003G020082E0LogH5)) = q11EdgeS003G020082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082E0LogY ^ 2) 4 1 q11EdgeS003G020082E0LogH5 q11EdgeS003G020082E0LogH4 q11EdgeS003G020082E0LogH5_exact hBridge32
theorem q11EdgeS003G020082E0LogH3_exact : hsum (q11EdgeS003G020082E0LogY ^ 2) 3 3 = q11EdgeS003G020082E0LogH3 := by
  have hBridge1 : q11EdgeS003G020082E0LogY = N3.frac (-160774459625) (938737168151) := rfl
  have hInt2 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160774459625 : Int) * (-160774459625 : Int) * (881227470868158848758801 : Int) = (25848426867710755140625 : Int) * 938737168151 * 938737168151 := rfl
  have hBridge6 : (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) = N3.frac (25848426867710755140625) (881227470868158848758801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E0LogY ^ 2) = (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) := pow_two q11EdgeS003G020082E0LogY
  have hBridge8 : (q11EdgeS003G020082E0LogY ^ 2) = N3.frac (25848426867710755140625) (881227470868158848758801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082E0LogH3 = N3.frac (78675649054923818315634239138305782406393847489999) (538157365800995384450179503980366669072464545617493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082E0LogH4 = N3.frac (9926138021359144132612436) (87241519615947726027121299) := rfl
  have hInt19 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87241519615947726027121299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76879623685856483492882786282909524153209220802499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25848426867710755140625 : Int) * (9926138021359144132612436 : Int) * (76879623685856483492882786282909524153209220802499 : Int) = (256575052723904974678778979342322607597803812500 : Int) * 881227470868158848758801 * 87241519615947726027121299 := rfl
  have hBridge23 : ((q11EdgeS003G020082E0LogY ^ 2) * q11EdgeS003G020082E0LogH4) = N3.frac (256575052723904974678778979342322607597803812500) (76879623685856483492882786282909524153209220802499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76879623685856483492882786282909524153209220802499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (538157365800995384450179503980366669072464545617493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76879623685856483492882786282909524153209220802499 + (256575052723904974678778979342322607597803812500 : Int) * 7) * (538157365800995384450179503980366669072464545617493 : Int) = (78675649054923818315634239138305782406393847489999 : Int) * 7 * 76879623685856483492882786282909524153209220802499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082E0LogY ^ 2) * q11EdgeS003G020082E0LogH4)) = N3.frac (78675649054923818315634239138305782406393847489999) (538157365800995384450179503980366669072464545617493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (538157365800995384450179503980366669072464545617493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (538157365800995384450179503980366669072464545617493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78675649054923818315634239138305782406393847489999 : Int) * 538157365800995384450179503980366669072464545617493 = (78675649054923818315634239138305782406393847489999 : Int) * 538157365800995384450179503980366669072464545617493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082E0LogY ^ 2) * q11EdgeS003G020082E0LogH4)) = q11EdgeS003G020082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082E0LogY ^ 2) 3 2 q11EdgeS003G020082E0LogH4 q11EdgeS003G020082E0LogH3 q11EdgeS003G020082E0LogH4_exact hBridge32
theorem q11EdgeS003G020082E0LogH2_exact : hsum (q11EdgeS003G020082E0LogY ^ 2) 2 4 = q11EdgeS003G020082E0LogH2 := by
  have hBridge1 : q11EdgeS003G020082E0LogY = N3.frac (-160774459625) (938737168151) := rfl
  have hInt2 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160774459625 : Int) * (-160774459625 : Int) * (881227470868158848758801 : Int) = (25848426867710755140625 : Int) * 938737168151 * 938737168151 := rfl
  have hBridge6 : (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) = N3.frac (25848426867710755140625) (881227470868158848758801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E0LogY ^ 2) = (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) := pow_two q11EdgeS003G020082E0LogY
  have hBridge8 : (q11EdgeS003G020082E0LogY ^ 2) = N3.frac (25848426867710755140625) (881227470868158848758801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082E0LogH2 = N3.frac (484407263198211140795549434282835883139490868264769690312566451419793852768) (2371195271969408826327850614416097498720211890192786007178456706035816529465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082E0LogH3 = N3.frac (78675649054923818315634239138305782406393847489999) (538157365800995384450179503980366669072464545617493) := rfl
  have hInt19 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (538157365800995384450179503980366669072464545617493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (474239054393881765265570122883219499744042378038557201435691341207163305893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25848426867710755140625 : Int) * (78675649054923818315634239138305782406393847489999 : Int) * (474239054393881765265570122883219499744042378038557201435691341207163305893 : Int) = (2033641760865875105995862279923276679089698045242497775375022042526109375 : Int) * 881227470868158848758801 * 538157365800995384450179503980366669072464545617493 := rfl
  have hBridge23 : ((q11EdgeS003G020082E0LogY ^ 2) * q11EdgeS003G020082E0LogH3) = N3.frac (2033641760865875105995862279923276679089698045242497775375022042526109375) (474239054393881765265570122883219499744042378038557201435691341207163305893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (474239054393881765265570122883219499744042378038557201435691341207163305893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2371195271969408826327850614416097498720211890192786007178456706035816529465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 474239054393881765265570122883219499744042378038557201435691341207163305893 + (2033641760865875105995862279923276679089698045242497775375022042526109375 : Int) * 5) * (2371195271969408826327850614416097498720211890192786007178456706035816529465 : Int) = (484407263198211140795549434282835883139490868264769690312566451419793852768 : Int) * 5 * 474239054393881765265570122883219499744042378038557201435691341207163305893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082E0LogY ^ 2) * q11EdgeS003G020082E0LogH3)) = N3.frac (484407263198211140795549434282835883139490868264769690312566451419793852768) (2371195271969408826327850614416097498720211890192786007178456706035816529465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2371195271969408826327850614416097498720211890192786007178456706035816529465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2371195271969408826327850614416097498720211890192786007178456706035816529465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (484407263198211140795549434282835883139490868264769690312566451419793852768 : Int) * 2371195271969408826327850614416097498720211890192786007178456706035816529465 = (484407263198211140795549434282835883139490868264769690312566451419793852768 : Int) * 2371195271969408826327850614416097498720211890192786007178456706035816529465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082E0LogY ^ 2) * q11EdgeS003G020082E0LogH3)) = q11EdgeS003G020082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082E0LogY ^ 2) 2 3 q11EdgeS003G020082E0LogH3 q11EdgeS003G020082E0LogH2 q11EdgeS003G020082E0LogH3_exact hBridge32
theorem q11EdgeS003G020082E0LogH1_exact : hsum (q11EdgeS003G020082E0LogY ^ 2) 1 5 = q11EdgeS003G020082E0LogH1 := by
  have hBridge1 : q11EdgeS003G020082E0LogY = N3.frac (-160774459625) (938737168151) := rfl
  have hInt2 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160774459625 : Int) * (-160774459625 : Int) * (881227470868158848758801 : Int) = (25848426867710755140625 : Int) * 938737168151 * 938737168151 := rfl
  have hBridge6 : (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) = N3.frac (25848426867710755140625) (881227470868158848758801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E0LogY ^ 2) = (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) := pow_two q11EdgeS003G020082E0LogY
  have hBridge8 : (q11EdgeS003G020082E0LogY ^ 2) = N3.frac (25848426867710755140625) (881227470868158848758801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082E0LogH1 = N3.frac (141808393973535922891166202402974962507880553727931930578864097868129469051412779632809464390071431) (417912482490427642983167037790264274524902266614535290477868068391444249801514331101275214938914293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082E0LogH2 = N3.frac (484407263198211140795549434282835883139490868264769690312566451419793852768) (2371195271969408826327850614416097498720211890192786007178456706035816529465) := rfl
  have hInt19 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2371195271969408826327850614416097498720211890192786007178456706035816529465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (417912482490427642983167037790264274524902266614535290477868068391444249801514331101275214938914293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25848426867710755140625 : Int) * (484407263198211140795549434282835883139490868264769690312566451419793852768 : Int) * (417912482490427642983167037790264274524902266614535290477868068391444249801514331101275214938914293 : Int) = (2504233143393375230110523139553537666246464856420167086241408404314719117574669265717726077100000 : Int) * 881227470868158848758801 * 2371195271969408826327850614416097498720211890192786007178456706035816529465 := rfl
  have hBridge23 : ((q11EdgeS003G020082E0LogY ^ 2) * q11EdgeS003G020082E0LogH2) = N3.frac (2504233143393375230110523139553537666246464856420167086241408404314719117574669265717726077100000) (417912482490427642983167037790264274524902266614535290477868068391444249801514331101275214938914293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (417912482490427642983167037790264274524902266614535290477868068391444249801514331101275214938914293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (417912482490427642983167037790264274524902266614535290477868068391444249801514331101275214938914293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 417912482490427642983167037790264274524902266614535290477868068391444249801514331101275214938914293 + (2504233143393375230110523139553537666246464856420167086241408404314719117574669265717726077100000 : Int) * 3) * (417912482490427642983167037790264274524902266614535290477868068391444249801514331101275214938914293 : Int) = (141808393973535922891166202402974962507880553727931930578864097868129469051412779632809464390071431 : Int) * 3 * 417912482490427642983167037790264274524902266614535290477868068391444249801514331101275214938914293 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082E0LogY ^ 2) * q11EdgeS003G020082E0LogH2)) = N3.frac (141808393973535922891166202402974962507880553727931930578864097868129469051412779632809464390071431) (417912482490427642983167037790264274524902266614535290477868068391444249801514331101275214938914293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (417912482490427642983167037790264274524902266614535290477868068391444249801514331101275214938914293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (417912482490427642983167037790264274524902266614535290477868068391444249801514331101275214938914293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (141808393973535922891166202402974962507880553727931930578864097868129469051412779632809464390071431 : Int) * 417912482490427642983167037790264274524902266614535290477868068391444249801514331101275214938914293 = (141808393973535922891166202402974962507880553727931930578864097868129469051412779632809464390071431 : Int) * 417912482490427642983167037790264274524902266614535290477868068391444249801514331101275214938914293 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082E0LogY ^ 2) * q11EdgeS003G020082E0LogH2)) = q11EdgeS003G020082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082E0LogY ^ 2) 1 4 q11EdgeS003G020082E0LogH2 q11EdgeS003G020082E0LogH1 q11EdgeS003G020082E0LogH2_exact hBridge32
theorem q11EdgeS003G020082E0LogH0_exact : hsum (q11EdgeS003G020082E0LogY ^ 2) 0 6 = q11EdgeS003G020082E0LogH0 := by
  have hBridge1 : q11EdgeS003G020082E0LogY = N3.frac (-160774459625) (938737168151) := rfl
  have hInt2 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160774459625 : Int) * (-160774459625 : Int) * (881227470868158848758801 : Int) = (25848426867710755140625 : Int) * 938737168151 * 938737168151 := rfl
  have hBridge6 : (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) = N3.frac (25848426867710755140625) (881227470868158848758801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E0LogY ^ 2) = (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) := pow_two q11EdgeS003G020082E0LogY
  have hBridge8 : (q11EdgeS003G020082E0LogY ^ 2) = N3.frac (25848426867710755140625) (881227470868158848758801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082E0LogH0 = N3.frac (371941483890125728606191911195707960086179697121981175592318440285351974079630706513371476001913226625363600179271768427068) (368275959989273270724941784485149542113803506035377620123960951548366690599234697292522269972338184853527667352477568442693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082E0LogH1 = N3.frac (141808393973535922891166202402974962507880553727931930578864097868129469051412779632809464390071431) (417912482490427642983167037790264274524902266614535290477868068391444249801514331101275214938914293) := rfl
  have hInt19 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (417912482490427642983167037790264274524902266614535290477868068391444249801514331101275214938914293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (368275959989273270724941784485149542113803506035377620123960951548366690599234697292522269972338184853527667352477568442693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25848426867710755140625 : Int) * (141808393973535922891166202402974962507880553727931930578864097868129469051412779632809464390071431 : Int) * (368275959989273270724941784485149542113803506035377620123960951548366690599234697292522269972338184853527667352477568442693 : Int) = (3665523900852457881250126710558417972376191086603555468357488736985283480396009220849206029575041771835932826794199984375 : Int) * 881227470868158848758801 * 417912482490427642983167037790264274524902266614535290477868068391444249801514331101275214938914293 := rfl
  have hBridge23 : ((q11EdgeS003G020082E0LogY ^ 2) * q11EdgeS003G020082E0LogH1) = N3.frac (3665523900852457881250126710558417972376191086603555468357488736985283480396009220849206029575041771835932826794199984375) (368275959989273270724941784485149542113803506035377620123960951548366690599234697292522269972338184853527667352477568442693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (368275959989273270724941784485149542113803506035377620123960951548366690599234697292522269972338184853527667352477568442693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (368275959989273270724941784485149542113803506035377620123960951548366690599234697292522269972338184853527667352477568442693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 368275959989273270724941784485149542113803506035377620123960951548366690599234697292522269972338184853527667352477568442693 + (3665523900852457881250126710558417972376191086603555468357488736985283480396009220849206029575041771835932826794199984375 : Int) * 1) * (368275959989273270724941784485149542113803506035377620123960951548366690599234697292522269972338184853527667352477568442693 : Int) = (371941483890125728606191911195707960086179697121981175592318440285351974079630706513371476001913226625363600179271768427068 : Int) * 1 * 368275959989273270724941784485149542113803506035377620123960951548366690599234697292522269972338184853527667352477568442693 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082E0LogY ^ 2) * q11EdgeS003G020082E0LogH1)) = N3.frac (371941483890125728606191911195707960086179697121981175592318440285351974079630706513371476001913226625363600179271768427068) (368275959989273270724941784485149542113803506035377620123960951548366690599234697292522269972338184853527667352477568442693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (368275959989273270724941784485149542113803506035377620123960951548366690599234697292522269972338184853527667352477568442693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (368275959989273270724941784485149542113803506035377620123960951548366690599234697292522269972338184853527667352477568442693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (371941483890125728606191911195707960086179697121981175592318440285351974079630706513371476001913226625363600179271768427068 : Int) * 368275959989273270724941784485149542113803506035377620123960951548366690599234697292522269972338184853527667352477568442693 = (371941483890125728606191911195707960086179697121981175592318440285351974079630706513371476001913226625363600179271768427068 : Int) * 368275959989273270724941784485149542113803506035377620123960951548366690599234697292522269972338184853527667352477568442693 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082E0LogY ^ 2) * q11EdgeS003G020082E0LogH1)) = q11EdgeS003G020082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082E0LogY ^ 2) 0 5 q11EdgeS003G020082E0LogH1 q11EdgeS003G020082E0LogH0 q11EdgeS003G020082E0LogH1_exact hBridge32
theorem q11EdgeS003G020082E0LogP0_exact : (q11EdgeS003G020082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G020082E0LogP0 := by
  have hBridge1 : q11EdgeS003G020082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G020082E0LogP1_exact : (q11EdgeS003G020082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G020082E0LogP1 := by
  have hBridge1 : q11EdgeS003G020082E0LogP1 = N3.frac (25848426867710755140625) (881227470868158848758801) := rfl
  have hBridge2 : q11EdgeS003G020082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082E0LogY = N3.frac (-160774459625) (938737168151) := rfl
  have hInt4 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160774459625 : Int) * (-160774459625 : Int) * (881227470868158848758801 : Int) = (25848426867710755140625 : Int) * 938737168151 * 938737168151 := rfl
  have hBridge8 : (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) = N3.frac (25848426867710755140625) (881227470868158848758801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E0LogY ^ 2) = (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) := pow_two q11EdgeS003G020082E0LogY
  have hBridge10 : (q11EdgeS003G020082E0LogY ^ 2) = N3.frac (25848426867710755140625) (881227470868158848758801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (25848426867710755140625 : Int) * (881227470868158848758801 : Int) = (25848426867710755140625 : Int) * 1 * 881227470868158848758801 := rfl
  have hBridge15 : (q11EdgeS003G020082E0LogP0 * (q11EdgeS003G020082E0LogY ^ 2)) = N3.frac (25848426867710755140625) (881227470868158848758801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25848426867710755140625 : Int) * 881227470868158848758801 = (25848426867710755140625 : Int) * 881227470868158848758801 := rfl
  have hBridge19 : (q11EdgeS003G020082E0LogP0 * (q11EdgeS003G020082E0LogY ^ 2)) = q11EdgeS003G020082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E0LogY ^ 2) 0 q11EdgeS003G020082E0LogP0 q11EdgeS003G020082E0LogP1 q11EdgeS003G020082E0LogP0_exact hBridge19
theorem q11EdgeS003G020082E0LogP2_exact : (q11EdgeS003G020082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G020082E0LogP2 := by
  have hBridge1 : q11EdgeS003G020082E0LogP2 = N3.frac (668141171535391240235084399213674863525390625) (776561855412691752453361477605146708618274957601) := rfl
  have hBridge2 : q11EdgeS003G020082E0LogP1 = N3.frac (25848426867710755140625) (881227470868158848758801) := rfl
  have hBridge3 : q11EdgeS003G020082E0LogY = N3.frac (-160774459625) (938737168151) := rfl
  have hInt4 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160774459625 : Int) * (-160774459625 : Int) * (881227470868158848758801 : Int) = (25848426867710755140625 : Int) * 938737168151 * 938737168151 := rfl
  have hBridge8 : (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) = N3.frac (25848426867710755140625) (881227470868158848758801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E0LogY ^ 2) = (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) := pow_two q11EdgeS003G020082E0LogY
  have hBridge10 : (q11EdgeS003G020082E0LogY ^ 2) = N3.frac (25848426867710755140625) (881227470868158848758801) := hBridge9.trans hBridge8
  have hInt11 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (776561855412691752453361477605146708618274957601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25848426867710755140625 : Int) * (25848426867710755140625 : Int) * (776561855412691752453361477605146708618274957601 : Int) = (668141171535391240235084399213674863525390625 : Int) * 881227470868158848758801 * 881227470868158848758801 := rfl
  have hBridge15 : (q11EdgeS003G020082E0LogP1 * (q11EdgeS003G020082E0LogY ^ 2)) = N3.frac (668141171535391240235084399213674863525390625) (776561855412691752453361477605146708618274957601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (776561855412691752453361477605146708618274957601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (776561855412691752453361477605146708618274957601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (668141171535391240235084399213674863525390625 : Int) * 776561855412691752453361477605146708618274957601 = (668141171535391240235084399213674863525390625 : Int) * 776561855412691752453361477605146708618274957601 := rfl
  have hBridge19 : (q11EdgeS003G020082E0LogP1 * (q11EdgeS003G020082E0LogY ^ 2)) = q11EdgeS003G020082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E0LogY ^ 2) 1 q11EdgeS003G020082E0LogP1 q11EdgeS003G020082E0LogP2 q11EdgeS003G020082E0LogP1_exact hBridge19
theorem q11EdgeS003G020082E0LogP3_exact : (q11EdgeS003G020082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G020082E0LogP3 := by
  have hBridge1 : q11EdgeS003G020082E0LogP3 = N3.frac (17270398209739147347780996228764987586374124484967938571929931640625) (684327639818011205289422976743462481593134744644382686054388659750596401) := rfl
  have hBridge2 : q11EdgeS003G020082E0LogP2 = N3.frac (668141171535391240235084399213674863525390625) (776561855412691752453361477605146708618274957601) := rfl
  have hBridge3 : q11EdgeS003G020082E0LogY = N3.frac (-160774459625) (938737168151) := rfl
  have hInt4 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160774459625 : Int) * (-160774459625 : Int) * (881227470868158848758801 : Int) = (25848426867710755140625 : Int) * 938737168151 * 938737168151 := rfl
  have hBridge8 : (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) = N3.frac (25848426867710755140625) (881227470868158848758801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E0LogY ^ 2) = (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) := pow_two q11EdgeS003G020082E0LogY
  have hBridge10 : (q11EdgeS003G020082E0LogY ^ 2) = N3.frac (25848426867710755140625) (881227470868158848758801) := hBridge9.trans hBridge8
  have hInt11 : (776561855412691752453361477605146708618274957601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (684327639818011205289422976743462481593134744644382686054388659750596401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (668141171535391240235084399213674863525390625 : Int) * (25848426867710755140625 : Int) * (684327639818011205289422976743462481593134744644382686054388659750596401 : Int) = (17270398209739147347780996228764987586374124484967938571929931640625 : Int) * 776561855412691752453361477605146708618274957601 * 881227470868158848758801 := rfl
  have hBridge15 : (q11EdgeS003G020082E0LogP2 * (q11EdgeS003G020082E0LogY ^ 2)) = N3.frac (17270398209739147347780996228764987586374124484967938571929931640625) (684327639818011205289422976743462481593134744644382686054388659750596401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (684327639818011205289422976743462481593134744644382686054388659750596401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (684327639818011205289422976743462481593134744644382686054388659750596401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17270398209739147347780996228764987586374124484967938571929931640625 : Int) * 684327639818011205289422976743462481593134744644382686054388659750596401 = (17270398209739147347780996228764987586374124484967938571929931640625 : Int) * 684327639818011205289422976743462481593134744644382686054388659750596401 := rfl
  have hBridge19 : (q11EdgeS003G020082E0LogP2 * (q11EdgeS003G020082E0LogY ^ 2)) = q11EdgeS003G020082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E0LogY ^ 2) 2 q11EdgeS003G020082E0LogP2 q11EdgeS003G020082E0LogP3 q11EdgeS003G020082E0LogP2_exact hBridge19
theorem q11EdgeS003G020082E0LogP4_exact : (q11EdgeS003G020082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G020082E0LogP4 := by
  have hBridge1 : q11EdgeS003G020082E0LogP4 = N3.frac (446412625100685101674266991669374261112832855872877521198453899939313058912754058837890625) (603048315282002370827080862612213960353394324119098543258106880795734848198433378212518347675201) := rfl
  have hBridge2 : q11EdgeS003G020082E0LogP3 = N3.frac (17270398209739147347780996228764987586374124484967938571929931640625) (684327639818011205289422976743462481593134744644382686054388659750596401) := rfl
  have hBridge3 : q11EdgeS003G020082E0LogY = N3.frac (-160774459625) (938737168151) := rfl
  have hInt4 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160774459625 : Int) * (-160774459625 : Int) * (881227470868158848758801 : Int) = (25848426867710755140625 : Int) * 938737168151 * 938737168151 := rfl
  have hBridge8 : (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) = N3.frac (25848426867710755140625) (881227470868158848758801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E0LogY ^ 2) = (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) := pow_two q11EdgeS003G020082E0LogY
  have hBridge10 : (q11EdgeS003G020082E0LogY ^ 2) = N3.frac (25848426867710755140625) (881227470868158848758801) := hBridge9.trans hBridge8
  have hInt11 : (684327639818011205289422976743462481593134744644382686054388659750596401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (603048315282002370827080862612213960353394324119098543258106880795734848198433378212518347675201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17270398209739147347780996228764987586374124484967938571929931640625 : Int) * (25848426867710755140625 : Int) * (603048315282002370827080862612213960353394324119098543258106880795734848198433378212518347675201 : Int) = (446412625100685101674266991669374261112832855872877521198453899939313058912754058837890625 : Int) * 684327639818011205289422976743462481593134744644382686054388659750596401 * 881227470868158848758801 := rfl
  have hBridge15 : (q11EdgeS003G020082E0LogP3 * (q11EdgeS003G020082E0LogY ^ 2)) = N3.frac (446412625100685101674266991669374261112832855872877521198453899939313058912754058837890625) (603048315282002370827080862612213960353394324119098543258106880795734848198433378212518347675201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (603048315282002370827080862612213960353394324119098543258106880795734848198433378212518347675201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (603048315282002370827080862612213960353394324119098543258106880795734848198433378212518347675201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (446412625100685101674266991669374261112832855872877521198453899939313058912754058837890625 : Int) * 603048315282002370827080862612213960353394324119098543258106880795734848198433378212518347675201 = (446412625100685101674266991669374261112832855872877521198453899939313058912754058837890625 : Int) * 603048315282002370827080862612213960353394324119098543258106880795734848198433378212518347675201 := rfl
  have hBridge19 : (q11EdgeS003G020082E0LogP3 * (q11EdgeS003G020082E0LogY ^ 2)) = q11EdgeS003G020082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E0LogY ^ 2) 3 q11EdgeS003G020082E0LogP3 q11EdgeS003G020082E0LogP4 q11EdgeS003G020082E0LogP3_exact hBridge19
theorem q11EdgeS003G020082E0LogP5_exact : (q11EdgeS003G020082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G020082E0LogP5 := by
  have hBridge1 : q11EdgeS003G020082E0LogP5 = N3.frac (11539064092737837430353962434222254890634983916687833041014525245755077861708331955582064249552786350250244140625) (531422741687263016919107914119984909255127714336764242603118256202549337084032752225861861431945432689073113062738194001) := rfl
  have hBridge2 : q11EdgeS003G020082E0LogP4 = N3.frac (446412625100685101674266991669374261112832855872877521198453899939313058912754058837890625) (603048315282002370827080862612213960353394324119098543258106880795734848198433378212518347675201) := rfl
  have hBridge3 : q11EdgeS003G020082E0LogY = N3.frac (-160774459625) (938737168151) := rfl
  have hInt4 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160774459625 : Int) * (-160774459625 : Int) * (881227470868158848758801 : Int) = (25848426867710755140625 : Int) * 938737168151 * 938737168151 := rfl
  have hBridge8 : (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) = N3.frac (25848426867710755140625) (881227470868158848758801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E0LogY ^ 2) = (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) := pow_two q11EdgeS003G020082E0LogY
  have hBridge10 : (q11EdgeS003G020082E0LogY ^ 2) = N3.frac (25848426867710755140625) (881227470868158848758801) := hBridge9.trans hBridge8
  have hInt11 : (603048315282002370827080862612213960353394324119098543258106880795734848198433378212518347675201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (531422741687263016919107914119984909255127714336764242603118256202549337084032752225861861431945432689073113062738194001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (446412625100685101674266991669374261112832855872877521198453899939313058912754058837890625 : Int) * (25848426867710755140625 : Int) * (531422741687263016919107914119984909255127714336764242603118256202549337084032752225861861431945432689073113062738194001 : Int) = (11539064092737837430353962434222254890634983916687833041014525245755077861708331955582064249552786350250244140625 : Int) * 603048315282002370827080862612213960353394324119098543258106880795734848198433378212518347675201 * 881227470868158848758801 := rfl
  have hBridge15 : (q11EdgeS003G020082E0LogP4 * (q11EdgeS003G020082E0LogY ^ 2)) = N3.frac (11539064092737837430353962434222254890634983916687833041014525245755077861708331955582064249552786350250244140625) (531422741687263016919107914119984909255127714336764242603118256202549337084032752225861861431945432689073113062738194001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (531422741687263016919107914119984909255127714336764242603118256202549337084032752225861861431945432689073113062738194001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (531422741687263016919107914119984909255127714336764242603118256202549337084032752225861861431945432689073113062738194001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11539064092737837430353962434222254890634983916687833041014525245755077861708331955582064249552786350250244140625 : Int) * 531422741687263016919107914119984909255127714336764242603118256202549337084032752225861861431945432689073113062738194001 = (11539064092737837430353962434222254890634983916687833041014525245755077861708331955582064249552786350250244140625 : Int) * 531422741687263016919107914119984909255127714336764242603118256202549337084032752225861861431945432689073113062738194001 := rfl
  have hBridge19 : (q11EdgeS003G020082E0LogP4 * (q11EdgeS003G020082E0LogY ^ 2)) = q11EdgeS003G020082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E0LogY ^ 2) 4 q11EdgeS003G020082E0LogP4 q11EdgeS003G020082E0LogP5 q11EdgeS003G020082E0LogP4_exact hBridge19
theorem q11EdgeS003G020082E0LogP6_exact : (q11EdgeS003G020082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G020082E0LogP6 := by
  have hBridge1 : q11EdgeS003G020082E0LogP6 = N3.frac (298266654322961145744154373588728872777873071049524535218620241356918132585972821288328409953284346759937958573573268949985504150390625) (468304318618889675251652606673465678432400817170344365194790608696551070432802182711921309614538656676276779627929612266092316964627475194152801) := rfl
  have hBridge2 : q11EdgeS003G020082E0LogP5 = N3.frac (11539064092737837430353962434222254890634983916687833041014525245755077861708331955582064249552786350250244140625) (531422741687263016919107914119984909255127714336764242603118256202549337084032752225861861431945432689073113062738194001) := rfl
  have hBridge3 : q11EdgeS003G020082E0LogY = N3.frac (-160774459625) (938737168151) := rfl
  have hInt4 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160774459625 : Int) * (-160774459625 : Int) * (881227470868158848758801 : Int) = (25848426867710755140625 : Int) * 938737168151 * 938737168151 := rfl
  have hBridge8 : (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) = N3.frac (25848426867710755140625) (881227470868158848758801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E0LogY ^ 2) = (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) := pow_two q11EdgeS003G020082E0LogY
  have hBridge10 : (q11EdgeS003G020082E0LogY ^ 2) = N3.frac (25848426867710755140625) (881227470868158848758801) := hBridge9.trans hBridge8
  have hInt11 : (531422741687263016919107914119984909255127714336764242603118256202549337084032752225861861431945432689073113062738194001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (468304318618889675251652606673465678432400817170344365194790608696551070432802182711921309614538656676276779627929612266092316964627475194152801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11539064092737837430353962434222254890634983916687833041014525245755077861708331955582064249552786350250244140625 : Int) * (25848426867710755140625 : Int) * (468304318618889675251652606673465678432400817170344365194790608696551070432802182711921309614538656676276779627929612266092316964627475194152801 : Int) = (298266654322961145744154373588728872777873071049524535218620241356918132585972821288328409953284346759937958573573268949985504150390625 : Int) * 531422741687263016919107914119984909255127714336764242603118256202549337084032752225861861431945432689073113062738194001 * 881227470868158848758801 := rfl
  have hBridge15 : (q11EdgeS003G020082E0LogP5 * (q11EdgeS003G020082E0LogY ^ 2)) = N3.frac (298266654322961145744154373588728872777873071049524535218620241356918132585972821288328409953284346759937958573573268949985504150390625) (468304318618889675251652606673465678432400817170344365194790608696551070432802182711921309614538656676276779627929612266092316964627475194152801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (468304318618889675251652606673465678432400817170344365194790608696551070432802182711921309614538656676276779627929612266092316964627475194152801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (468304318618889675251652606673465678432400817170344365194790608696551070432802182711921309614538656676276779627929612266092316964627475194152801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (298266654322961145744154373588728872777873071049524535218620241356918132585972821288328409953284346759937958573573268949985504150390625 : Int) * 468304318618889675251652606673465678432400817170344365194790608696551070432802182711921309614538656676276779627929612266092316964627475194152801 = (298266654322961145744154373588728872777873071049524535218620241356918132585972821288328409953284346759937958573573268949985504150390625 : Int) * 468304318618889675251652606673465678432400817170344365194790608696551070432802182711921309614538656676276779627929612266092316964627475194152801 := rfl
  have hBridge19 : (q11EdgeS003G020082E0LogP5 * (q11EdgeS003G020082E0LogY ^ 2)) = q11EdgeS003G020082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E0LogY ^ 2) 5 q11EdgeS003G020082E0LogP5 q11EdgeS003G020082E0LogP6 q11EdgeS003G020082E0LogP5_exact hBridge19
def q11EdgeS003G020082E0LogPositive : QI := ⟨((953001014291 : Rat) / 549755813888), ((1906002029079 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G020082E0LogPositive_exact : logPos q11EdgeS003G020082E0LogArgument q11EdgeS003G020082E0LogK = q11EdgeS003G020082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G020082E0LogArgument q11EdgeS003G020082E0LogK q11EdgeS003G020082E0LogDown q11EdgeS003G020082E0LogUp q11EdgeS003G020082E0LogY q11EdgeS003G020082E0LogH0 q11EdgeS003G020082E0LogP6 q11EdgeS003G020082E0LogPositive
    q11EdgeS003G020082E0LogDown_exact q11EdgeS003G020082E0LogUp_exact q11EdgeS003G020082E0LogY_exact q11EdgeS003G020082E0LogH0_exact q11EdgeS003G020082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082E0LogDown = N3.frac (388981354263) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G020082E0LogUp = N3.frac (777962708527) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G020082E0LogY = N3.frac (-160774459625) (938737168151) := rfl
  have hBridge7 : q11EdgeS003G020082E0LogH0 = N3.frac (371941483890125728606191911195707960086179697121981175592318440285351974079630706513371476001913226625363600179271768427068) (368275959989273270724941784485149542113803506035377620123960951548366690599234697292522269972338184853527667352477568442693) := rfl
  have hBridge8 : q11EdgeS003G020082E0LogP6 = N3.frac (298266654322961145744154373588728872777873071049524535218620241356918132585972821288328409953284346759937958573573268949985504150390625) (468304318618889675251652606673465678432400817170344365194790608696551070432802182711921309614538656676276779627929612266092316964627475194152801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (388981354263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388981354262 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G020082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (938737168151 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 938737168150 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-160774459625 : Int) * 1 < (0 : Int) * 938737168151 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160774459624 rfl
  have hBridge16 : q11EdgeS003G020082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G020082E0LogY) = N3.frac (160774459625) (938737168151) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-160774459625) (938737168151))
  have hInt18 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (368275959989273270724941784485149542113803506035377620123960951548366690599234697292522269972338184853527667352477568442693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (345714331778421370496809421611921828677666217823305624337088933237817065842461172984204062581935048753484123172993528153643909948270643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-160774459625 : Int) * (371941483890125728606191911195707960086179697121981175592318440285351974079630706513371476001913226625363600179271768427068 : Int) * (345714331778421370496809421611921828677666217823305624337088933237817065842461172984204062581935048753484123172993528153643909948270643 : Int) = (-59798691084555606889969908951535934902166609235432691215277236537800294435579633559244266891096254476832995137966971694879993923129500 : Int) * 938737168151 * 368275959989273270724941784485149542113803506035377620123960951548366690599234697292522269972338184853527667352477568442693 := rfl
  have hBridge22 : (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogH0) = N3.frac (-59798691084555606889969908951535934902166609235432691215277236537800294435579633559244266891096254476832995137966971694879993923129500) (345714331778421370496809421611921828677666217823305624337088933237817065842461172984204062581935048753484123172993528153643909948270643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (345714331778421370496809421611921828677666217823305624337088933237817065842461172984204062581935048753484123172993528153643909948270643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (345714331778421370496809421611921828677666217823305624337088933237817065842461172984204062581935048753484123172993528153643909948270643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-59798691084555606889969908951535934902166609235432691215277236537800294435579633559244266891096254476832995137966971694879993923129500 : Int) * (345714331778421370496809421611921828677666217823305624337088933237817065842461172984204062581935048753484123172993528153643909948270643 : Int) = (-119597382169111213779939817903071869804333218470865382430554473075600588871159267118488533782192508953665990275933943389759987846259000 : Int) * 1 * 345714331778421370496809421611921828677666217823305624337088933237817065842461172984204062581935048753484123172993528153643909948270643 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogH0)) = N3.frac (-119597382169111213779939817903071869804333218470865382430554473075600588871159267118488533782192508953665990275933943389759987846259000) (345714331778421370496809421611921828677666217823305624337088933237817065842461172984204062581935048753484123172993528153643909948270643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (468304318618889675251652606673465678432400817170344365194790608696551070432802182711921309614538656676276779627929612266092316964627475194152801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (439614669893180117161628396271466615324523939994667366360437503505209905138636466938560699615903307946607694050200531645826935506112692100407999324324640951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160774459625 : Int) * (298266654322961145744154373588728872777873071049524535218620241356918132585972821288328409953284346759937958573573268949985504150390625 : Int) * (439614669893180117161628396271466615324523939994667366360437503505209905138636466938560699615903307946607694050200531645826935506112692100407999324324640951 : Int) = (47953660172930748436887287916308256511497915654826538762952950542245589521873884197567696429774762344300144888191878120778710581362247467041015625 : Int) * 938737168151 * 468304318618889675251652606673465678432400817170344365194790608696551070432802182711921309614538656676276779627929612266092316964627475194152801 := rfl
  have hBridge32 : ((-q11EdgeS003G020082E0LogY) * q11EdgeS003G020082E0LogP6) = N3.frac (47953660172930748436887287916308256511497915654826538762952950542245589521873884197567696429774762344300144888191878120778710581362247467041015625) (439614669893180117161628396271466615324523939994667366360437503505209905138636466938560699615903307946607694050200531645826935506112692100407999324324640951) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (938737168151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-160774459625 : Int) * (-160774459625 : Int) * (881227470868158848758801 : Int) = (25848426867710755140625 : Int) * 938737168151 * 938737168151 := rfl
  have hBridge37 : (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) = N3.frac (25848426867710755140625) (881227470868158848758801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G020082E0LogY ^ 2) = (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogY) := pow_two q11EdgeS003G020082E0LogY
  have hBridge39 : (q11EdgeS003G020082E0LogY ^ 2) = N3.frac (25848426867710755140625) (881227470868158848758801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 881227470868158848758801 - (25848426867710755140625 : Int) * 1) * (881227470868158848758801 : Int) = (855379044000448093618176 : Int) * 1 * 881227470868158848758801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G020082E0LogY ^ 2)) = N3.frac (855379044000448093618176) (881227470868158848758801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (439614669893180117161628396271466615324523939994667366360437503505209905138636466938560699615903307946607694050200531645826935506112692100407999324324640951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (881227470868158848758801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (426719761347589904921374515205232422466706963138735895697648421085439600647583137532543212988264159732390329814350398830721169298085469095314170437829656576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (855379044000448093618176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (47953660172930748436887287916308256511497915654826538762952950542245589521873884197567696429774762344300144888191878120778710581362247467041015625 : Int) * 881227470868158848758801 * (426719761347589904921374515205232422466706963138735895697648421085439600647583137532543212988264159732390329814350398830721169298085469095314170437829656576 : Int) = (47953660172930748436887287916308256511497915654826538762952950542245589521873884197567696429774762344300144888191878120778710581362247467041015625 : Int) * 439614669893180117161628396271466615324523939994667366360437503505209905138636466938560699615903307946607694050200531645826935506112692100407999324324640951 * (855379044000448093618176 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G020082E0LogY) * q11EdgeS003G020082E0LogP6) / ((1 : Rat) - (q11EdgeS003G020082E0LogY ^ 2))) = N3.frac (47953660172930748436887287916308256511497915654826538762952950542245589521873884197567696429774762344300144888191878120778710581362247467041015625) (426719761347589904921374515205232422466706963138735895697648421085439600647583137532543212988264159732390329814350398830721169298085469095314170437829656576) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (426719761347589904921374515205232422466706963138735895697648421085439600647583137532543212988264159732390329814350398830721169298085469095314170437829656576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (213359880673794952460687257602616211233353481569367947848824210542719800323791568766271606494132079866195164907175199415360584649042734547657085218914828288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (47953660172930748436887287916308256511497915654826538762952950542245589521873884197567696429774762344300144888191878120778710581362247467041015625 : Int) * (213359880673794952460687257602616211233353481569367947848824210542719800323791568766271606494132079866195164907175199415360584649042734547657085218914828288 : Int) = (47953660172930748436887287916308256511497915654826538762952950542245589521873884197567696429774762344300144888191878120778710581362247467041015625 : Int) * 1 * 426719761347589904921374515205232422466706963138735895697648421085439600647583137532543212988264159732390329814350398830721169298085469095314170437829656576 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G020082E0LogY) * q11EdgeS003G020082E0LogP6) / ((1 : Rat) - (q11EdgeS003G020082E0LogY ^ 2)))) = N3.frac (47953660172930748436887287916308256511497915654826538762952950542245589521873884197567696429774762344300144888191878120778710581362247467041015625) (213359880673794952460687257602616211233353481569367947848824210542719800323791568766271606494132079866195164907175199415360584649042734547657085218914828288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G020082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G020082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G020082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G020082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((777962708527 : Int) * 549755813888 - (388981354263 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G020082E0LogUp - q11EdgeS003G020082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (777962708526 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (388981354263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (777962708526 : Int) = (1 : Int) * 1099511627776 * (388981354263 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G020082E0LogUp - q11EdgeS003G020082E0LogDown) / q11EdgeS003G020082E0LogDown) = N3.frac (1) (777962708526) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (345714331778421370496809421611921828677666217823305624337088933237817065842461172984204062581935048753484123172993528153643909948270643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (213359880673794952460687257602616211233353481569367947848824210542719800323791568766271606494132079866195164907175199415360584649042734547657085218914828288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (49286132435646634018418756506204344794904654242523995953078392635368273874795852385008741100144510449091083093557471064948295053928871680508786685569325334528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-119597382169111213779939817903071869804333218470865382430554473075600588871159267118488533782192508953665990275933943389759987846259000 : Int) * 213359880673794952460687257602616211233353481569367947848824210542719800323791568766271606494132079866195164907175199415360584649042734547657085218914828288 - (47953660172930748436887287916308256511497915654826538762952950542245589521873884197567696429774762344300144888191878120778710581362247467041015625 : Int) * 345714331778421370496809421611921828677666217823305624337088933237817065842461172984204062581935048753484123172993528153643909948270643) * (49286132435646634018418756506204344794904654242523995953078392635368273874795852385008741100144510449091083093557471064948295053928871680508786685569325334528 : Int) = (-17050182415205726699357850003313044995162996175565612174459903573006482330149324533253679040816839296203817918999480831406517023682504062217723161709141873375 : Int) * 345714331778421370496809421611921828677666217823305624337088933237817065842461172984204062581935048753484123172993528153643909948270643 * 213359880673794952460687257602616211233353481569367947848824210542719800323791568766271606494132079866195164907175199415360584649042734547657085218914828288 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082E0LogY) * q11EdgeS003G020082E0LogP6) / ((1 : Rat) - (q11EdgeS003G020082E0LogY ^ 2))))) = N3.frac (-17050182415205726699357850003313044995162996175565612174459903573006482330149324533253679040816839296203817918999480831406517023682504062217723161709141873375) (49286132435646634018418756506204344794904654242523995953078392635368273874795852385008741100144510449091083093557471064948295053928871680508786685569325334528) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G020082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (49286132435646634018418756506204344794904654242523995953078392635368273874795852385008741100144510449091083093557471064948295053928871680508786685569325334528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (23501459329436604508599642041303799054577185746442792870082088773426186501882482712272997427055602287812749430445418865656039740528522339109795897278464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-17050182415205726699357850003313044995162996175565612174459903573006482330149324533253679040816839296203817918999480831406517023682504062217723161709141873375 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 49286132435646634018418756506204344794904654242523995953078392635368273874795852385008741100144510449091083093557471064948295053928871680508786685569325334528) * (23501459329436604508599642041303799054577185746442792870082088773426186501882482712272997427055602287812749430445418865656039740528522339109795897278464000000000000000000000 : Int) = (40739750290018022951915464577001420672737809836823434606406068309969705913926523424885203223335688866286480030930766737989469884794819186591288791284168130365379706792189589 : Int) * 49286132435646634018418756506204344794904654242523995953078392635368273874795852385008741100144510449091083093557471064948295053928871680508786685569325334528 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082E0LogY) * q11EdgeS003G020082E0LogP6) / ((1 : Rat) - (q11EdgeS003G020082E0LogY ^ 2))))) + ((q11EdgeS003G020082E0LogK : Rat) * L2.lo)) = N3.frac (40739750290018022951915464577001420672737809836823434606406068309969705913926523424885203223335688866286480030930766737989469884794819186591288791284168130365379706792189589) (23501459329436604508599642041303799054577185746442792870082088773426186501882482712272997427055602287812749430445418865656039740528522339109795897278464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (345714331778421370496809421611921828677666217823305624337088933237817065842461172984204062581935048753484123172993528153643909948270643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (213359880673794952460687257602616211233353481569367947848824210542719800323791568766271606494132079866195164907175199415360584649042734547657085218914828288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (49286132435646634018418756506204344794904654242523995953078392635368273874795852385008741100144510449091083093557471064948295053928871680508786685569325334528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-119597382169111213779939817903071869804333218470865382430554473075600588871159267118488533782192508953665990275933943389759987846259000 : Int) * 213359880673794952460687257602616211233353481569367947848824210542719800323791568766271606494132079866195164907175199415360584649042734547657085218914828288 + (47953660172930748436887287916308256511497915654826538762952950542245589521873884197567696429774762344300144888191878120778710581362247467041015625 : Int) * 345714331778421370496809421611921828677666217823305624337088933237817065842461172984204062581935048753484123172993528153643909948270643) * (49286132435646634018418756506204344794904654242523995953078392635368273874795852385008741100144510449091083093557471064948295053928871680508786685569325334528 : Int) = (-17050182393051135699463844225471117977828581667253575141930042664522219179631862174147944541540563545647877715932813893061869331882739773628364831936192654625 : Int) * 345714331778421370496809421611921828677666217823305624337088933237817065842461172984204062581935048753484123172993528153643909948270643 * 213359880673794952460687257602616211233353481569367947848824210542719800323791568766271606494132079866195164907175199415360584649042734547657085218914828288 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082E0LogY) * q11EdgeS003G020082E0LogP6) / ((1 : Rat) - (q11EdgeS003G020082E0LogY ^ 2))))) = N3.frac (-17050182393051135699463844225471117977828581667253575141930042664522219179631862174147944541540563545647877715932813893061869331882739773628364831936192654625) (49286132435646634018418756506204344794904654242523995953078392635368273874795852385008741100144510449091083093557471064948295053928871680508786685569325334528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (49286132435646634018418756506204344794904654242523995953078392635368273874795852385008741100144510449091083093557471064948295053928871680508786685569325334528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (777962708526 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (49286132435646634018418756506204344794904654242523995953078392635368273874795852385008741100144510449091083093557471064948295053928871680508786685569325334528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-17050182393051135699463844225471117977828581667253575141930042664522219179631862174147944541540563545647877715932813893061869331882739773628364831936192654625 : Int) * 777962708526 + (1 : Int) * 49286132435646634018418756506204344794904654242523995953078392635368273874795852385008741100144510449091083093557471064948295053928871680508786685569325334528) * (49286132435646634018418756506204344794904654242523995953078392635368273874795852385008741100144510449091083093557471064948295053928871680508786685569325334528 : Int) = (-17050182392987782878183980191133356026333418793317400578467424639428217743979597568783718432692906791583675119461672351724984299185585390419516129496005291297 : Int) * 49286132435646634018418756506204344794904654242523995953078392635368273874795852385008741100144510449091083093557471064948295053928871680508786685569325334528 * 777962708526 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082E0LogY) * q11EdgeS003G020082E0LogP6) / ((1 : Rat) - (q11EdgeS003G020082E0LogY ^ 2))))) + ((q11EdgeS003G020082E0LogUp - q11EdgeS003G020082E0LogDown) / q11EdgeS003G020082E0LogDown)) = N3.frac (-17050182392987782878183980191133356026333418793317400578467424639428217743979597568783718432692906791583675119461672351724984299185585390419516129496005291297) (49286132435646634018418756506204344794904654242523995953078392635368273874795852385008741100144510449091083093557471064948295053928871680508786685569325334528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G020082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (49286132435646634018418756506204344794904654242523995953078392635368273874795852385008741100144510449091083093557471064948295053928871680508786685569325334528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (23501459329436604508599642041303799054577185746442792870082088773426186501882482712272997427055602287812749430445418865656039740528522339109795897278464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-17050182392987782878183980191133356026333418793317400578467424639428217743979597568783718432692906791583675119461672351724984299185585390419516129496005291297 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 49286132435646634018418756506204344794904654242523995953078392635368273874795852385008741100144510449091083093557471064948295053928871680508786685569325334528) * (23501459329436604508599642041303799054577185746442792870082088773426186501882482712272997427055602287812749430445418865656039740528522339109795897278464000000000000000000000 : Int) = (40739750300612364144791197098767429465083254350033170777354665691707337031761073396645030565249064750235363575298672360008668289954574457069085306450890998864909717042618731 : Int) * 49286132435646634018418756506204344794904654242523995953078392635368273874795852385008741100144510449091083093557471064948295053928871680508786685569325334528 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082E0LogY) * q11EdgeS003G020082E0LogP6) / ((1 : Rat) - (q11EdgeS003G020082E0LogY ^ 2))))) + ((q11EdgeS003G020082E0LogUp - q11EdgeS003G020082E0LogDown) / q11EdgeS003G020082E0LogDown)) + ((q11EdgeS003G020082E0LogK : Rat) * L2.hi)) = N3.frac (40739750300612364144791197098767429465083254350033170777354665691707337031761073396645030565249064750235363575298672360008668289954574457069085306450890998864909717042618731) (23501459329436604508599642041303799054577185746442792870082088773426186501882482712272997427055602287812749430445418865656039740528522339109795897278464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (23501459329436604508599642041303799054577185746442792870082088773426186501882482712272997427055602287812749430445418865656039740528522339109795897278464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1906002028582 : Int) * 23501459329436604508599642041303799054577185746442792870082088773426186501882482712272997427055602287812749430445418865656039740528522339109795897278464000000000000000000000 ≤ (40739750290018022951915464577001420672737809836823434606406068309969705913926523424885203223335688866286480030930766737989469884794819186591288791284168130365379706792189589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21946879680936039402006906779076515130300428402518865724921031641087107193245737876740801966027036958172694677454654870310336446409515485825945455043167051397978364590424064 rfl
  have hInt115 : (40739750290018022951915464577001420672737809836823434606406068309969705913926523424885203223335688866286480030930766737989469884794819186591288791284168130365379706792189589 : Int) * 1099511627776 < ((1906002028582 : Int)+1) * 23501459329436604508599642041303799054577185746442792870082088773426186501882482712272997427055602287812749430445418865656039740528522339109795897278464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1554579648500565106592735262227283924276757343923927145161057132339079308636744835532195461028565329640054752990763995345703294119006853283850442235296948602021635409575935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082E0LogY) * q11EdgeS003G020082E0LogP6) / ((1 : Rat) - (q11EdgeS003G020082E0LogY ^ 2))))) + ((q11EdgeS003G020082E0LogK : Rat) * L2.lo))) = N3.frac (1906002028582) 1099511627776 := root129_rdn_cert (1906002028582 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (23501459329436604508599642041303799054577185746442792870082088773426186501882482712272997427055602287812749430445418865656039740528522339109795897278464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1906002029079 : Int)-1) * 23501459329436604508599642041303799054577185746442792870082088773426186501882482712272997427055602287812749430445418865656039740528522339109795897278464000000000000000000000 < (40739750300612364144791197098767429465083254350033170777354665691707337031761073396645030565249064750235363575298672360008668289954574457069085306450890998864909717042618731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13824382473506442631910131750859849677541249978091311382599445746195105961596904621221306694428118848865204654797523884820299913099638944030913576327259312809289687557472255 rfl
  have hInt119 : (40739750300612364144791197098767429465083254350033170777354665691707337031761073396645030565249064750235363575298672360008668289954574457069085306450890998864909717042618731 : Int) * 1099511627776 ≤ (1906002029079 : Int) * 23501459329436604508599642041303799054577185746442792870082088773426186501882482712272997427055602287812749430445418865656039740528522339109795897278464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9677076855930161876689510290443949377035935768351481487482643027231080540285578091051690732627483438947544775647894980835739827428883395078882320951204687190710312442527744 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082E0LogY) * q11EdgeS003G020082E0LogP6) / ((1 : Rat) - (q11EdgeS003G020082E0LogY ^ 2))))) + ((q11EdgeS003G020082E0LogUp - q11EdgeS003G020082E0LogDown) / q11EdgeS003G020082E0LogDown)) + ((q11EdgeS003G020082E0LogK : Rat) * L2.hi))) = N3.frac (1906002029079) 1099511627776 := root129_rup_cert (1906002029079 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G020082E0LogPositive.lo = N3.frac (953001014291) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G020082E0LogPositive.hi = N3.frac (1906002029079) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1906002028582 : Int) * 549755813888 = (953001014291 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082E0LogY) * q11EdgeS003G020082E0LogP6) / ((1 : Rat) - (q11EdgeS003G020082E0LogY ^ 2))))) + ((q11EdgeS003G020082E0LogK : Rat) * L2.lo))) = q11EdgeS003G020082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1906002029079 : Int) * 1099511627776 = (1906002029079 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G020082E0LogY * q11EdgeS003G020082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082E0LogY) * q11EdgeS003G020082E0LogP6) / ((1 : Rat) - (q11EdgeS003G020082E0LogY ^ 2))))) + ((q11EdgeS003G020082E0LogUp - q11EdgeS003G020082E0LogDown) / q11EdgeS003G020082E0LogDown)) + ((q11EdgeS003G020082E0LogK : Rat) * L2.hi))) = q11EdgeS003G020082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G020082E0LogValue : QI := ⟨((953001014291 : Rat) / 549755813888), ((1906002029079 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G020082E0LogValue_exact : logI q11EdgeS003G020082E0LogArgument = q11EdgeS003G020082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G020082E0LogArgument q11EdgeS003G020082E0LogK q11EdgeS003G020082E0LogPositive q11EdgeS003G020082E0LogValue q11EdgeS003G020082E0LogK_exact q11EdgeS003G020082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082E0LogArgument = N3.frac (9181402717113471260283367959716612113939361) (1622034535864611819557033574258384025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1622034535864611819557033574258384025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1622034535864611819557033574258384024999999 rfl
  have hInt7 : (0 : Int) * 1622034535864611819557033574258384025000000 < (9181402717113471260283367959716612113939361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9181402717113471260283367959716612113939360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G020082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082E0LogPositive.lo = N3.frac (953001014291) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G020082E0LogPositive.hi = N3.frac (1906002029079) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G020082E0LogValue.lo = N3.frac (953001014291) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G020082E0LogValue.hi = N3.frac (1906002029079) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (953001014291 : Int) * 549755813888 = (953001014291 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G020082E0LogPositive.lo = q11EdgeS003G020082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1906002029079 : Int) * 1099511627776 = (1906002029079 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G020082E0LogPositive.hi = q11EdgeS003G020082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G020082E0AtanMagnitude : Rat := ((3004456602282025746769 : Rat) / 393247049725000000000)
def q11EdgeS003G020082E0AtanReduced : Rat := ((393247049725000000000 : Rat) / 3004456602282025746769)
def q11EdgeS003G020082E0AtanRatio : Rat := ((-1431468403382025746769 : Rat) / 12411073458853102987076)
def q11EdgeS003G020082E0AtanDown : Rat := ((-63407736629 : Rat) / 549755813888)
def q11EdgeS003G020082E0AtanUp : Rat := ((-126815473257 : Rat) / 1099511627776)
def q11EdgeS003G020082E0AtanIndex : Nat := 1
theorem q11EdgeS003G020082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G020082E0AtanArgument = q11EdgeS003G020082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G020082E0AtanArgument = N3.frac (3004456602282025746769) (393247049725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (0 : Int) * 393247049725000000000 ≤ (3004456602282025746769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3004456602282025746769 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G020082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G020082E0AtanMagnitude = N3.frac (3004456602282025746769) (393247049725000000000) := rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3004456602282025746769 : Int) * 393247049725000000000 = (3004456602282025746769 : Int) * 393247049725000000000 := rfl
  have hBridge11 : q11EdgeS003G020082E0AtanArgument = q11EdgeS003G020082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G020082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G020082E0AtanMagnitude = q11EdgeS003G020082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G020082E0AtanMagnitude = N3.frac (3004456602282025746769) (393247049725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (1 : Int) * 393247049725000000000 < (3004456602282025746769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2611209552557025746768 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G020082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3004456602282025746769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3004456602282025746769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 393247049725000000000 * (3004456602282025746769 : Int) = (393247049725000000000 : Int) * 1 * (3004456602282025746769 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G020082E0AtanMagnitude) = N3.frac (393247049725000000000) (3004456602282025746769) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G020082E0AtanReduced = N3.frac (393247049725000000000) (3004456602282025746769) := rfl
  have hInt14 : (3004456602282025746769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3004456602282025746769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (393247049725000000000 : Int) * 3004456602282025746769 = (393247049725000000000 : Int) * 3004456602282025746769 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G020082E0AtanMagnitude) = q11EdgeS003G020082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G020082E0AtanIndex_exact : atIdx q11EdgeS003G020082E0AtanReduced = q11EdgeS003G020082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G020082E0AtanReduced = N3.frac (393247049725000000000) (3004456602282025746769) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3004456602282025746769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3004456602282025746768 rfl
  have hInt12 : (1 : Int) * 3004456602282025746769 ≤ (393247049725000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141519795517974253231 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G020082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3004456602282025746769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3004456602282025746768 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (393247049725000000000 : Int) * 8 < (3 : Int) * 3004456602282025746769 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5867393409046077240306 rfl
  have hBridge25 : q11EdgeS003G020082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G020082E0AtanIndex]
theorem q11EdgeS003G020082E0AtanRatio_exact : (q11EdgeS003G020082E0AtanReduced - (q11EdgeS003G020082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G020082E0AtanReduced * ((q11EdgeS003G020082E0AtanIndex : Rat) / 4)) = q11EdgeS003G020082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G020082E0AtanReduced = N3.frac (393247049725000000000) (3004456602282025746769) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G020082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G020082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G020082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G020082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3004456602282025746769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12017826409128102987076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((393247049725000000000 : Int) * 4 - (1 : Int) * 3004456602282025746769) * (12017826409128102987076 : Int) = (-1431468403382025746769 : Int) * 3004456602282025746769 * 4 := rfl
  have hBridge16 : (q11EdgeS003G020082E0AtanReduced - ((q11EdgeS003G020082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1431468403382025746769) (12017826409128102987076) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3004456602282025746769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3004456602282025746769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (393247049725000000000 : Int) * (1 : Int) * (3004456602282025746769 : Int) = (98311762431250000000 : Int) * 3004456602282025746769 * 4 := rfl
  have hBridge22 : (q11EdgeS003G020082E0AtanReduced * ((q11EdgeS003G020082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (98311762431250000000) (3004456602282025746769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3004456602282025746769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3004456602282025746769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3004456602282025746769 + (98311762431250000000 : Int) * 1) * (3004456602282025746769 : Int) = (3102768364713275746769 : Int) * 1 * 3004456602282025746769 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G020082E0AtanReduced * ((q11EdgeS003G020082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3102768364713275746769) (3004456602282025746769) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12017826409128102987076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3004456602282025746769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12411073458853102987076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3102768364713275746769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1431468403382025746769 : Int) * 3004456602282025746769 * (12411073458853102987076 : Int) = (-1431468403382025746769 : Int) * 12017826409128102987076 * (3102768364713275746769 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082E0AtanReduced - ((q11EdgeS003G020082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082E0AtanReduced * ((q11EdgeS003G020082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1431468403382025746769) (12411073458853102987076) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G020082E0AtanRatio = N3.frac (-1431468403382025746769) (12411073458853102987076) := rfl
  have hInt35 : (12411073458853102987076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12411073458853102987076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1431468403382025746769 : Int) * 12411073458853102987076 = (-1431468403382025746769 : Int) * 12411073458853102987076 := rfl
  have hBridge38 : ((q11EdgeS003G020082E0AtanReduced - ((q11EdgeS003G020082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082E0AtanReduced * ((q11EdgeS003G020082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G020082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G020082E0AtanDown_exact : rdn q11EdgeS003G020082E0AtanRatio = q11EdgeS003G020082E0AtanDown := by
  have hBridge1 : q11EdgeS003G020082E0AtanRatio = N3.frac (-1431468403382025746769) (12411073458853102987076) := rfl
  have hInt2 : 0 < (12411073458853102987076 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-126815473258 : Int) * 12411073458853102987076 ≤ (-1431468403382025746769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11776332797531234957864 rfl
  have hInt4 : (-1431468403382025746769 : Int) * 1099511627776 < ((-126815473258 : Int)+1) * 12411073458853102987076 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 634740661321868029211 rfl
  have hBridge5 : (rdn q11EdgeS003G020082E0AtanRatio) = N3.frac (-126815473258) 1099511627776 := root129_rdn_cert (-126815473258 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082E0AtanDown = N3.frac (-63407736629) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-126815473258 : Int) * 549755813888 = (-63407736629 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G020082E0AtanRatio) = q11EdgeS003G020082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G020082E0AtanUp_exact : rup q11EdgeS003G020082E0AtanRatio = q11EdgeS003G020082E0AtanUp := by
  have hBridge1 : q11EdgeS003G020082E0AtanRatio = N3.frac (-1431468403382025746769) (12411073458853102987076) := rfl
  have hInt2 : 0 < (12411073458853102987076 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-126815473257 : Int)-1) * 12411073458853102987076 < (-1431468403382025746769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11776332797531234957863 rfl
  have hInt4 : (-1431468403382025746769 : Int) * 1099511627776 ≤ (-126815473257 : Int) * 12411073458853102987076 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 634740661321868029212 rfl
  have hBridge5 : (rup q11EdgeS003G020082E0AtanRatio) = N3.frac (-126815473257) 1099511627776 := root129_rup_cert (-126815473257 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082E0AtanUp = N3.frac (-126815473257) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-126815473257 : Int) * 1099511627776 = (-126815473257 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G020082E0AtanRatio) = q11EdgeS003G020082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G020082E0AtanH0 : Rat := ((8699349399085936661157448872401426599971052927472505778526438829756087060941842104463369906767274942570612341463538200957 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G020082E0AtanH1 : Rat := ((9560776624506079689354498035499552470144542347132288897794497836069234037040688238350036488853083 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G020082E0AtanH2 : Rat := ((18951711721005776095132221548732558523625509880248648176591737909682459917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G020082E0AtanH3 : Rat := ((8950494444157757162793952411662636784359392786959 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G020082E0AtanH4 : Rat := ((3288361134360516575889215 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G020082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082E0AtanP1 : Rat := ((4020541064412628283641 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G020082E0AtanP2 : Rat := ((16164750450628230013263221968508517548216881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G020082E0AtanP3 : Rat := ((64991042982733336599889856425889975582785844987111445067052343721 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G020082E0AtanP4 : Rat := ((261299157131085565279595019517360597783208716629252437558765860712128123892702613368161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G020082E0AtanP5 : Rat := ((1050563991341937368828104219707859299465998414556416250979512824397204486119721888741137933662243495466554201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G020082E0AtanP6 : Rat := ((4223835667983492073291968573450386616779243446659942435376902761209217945034726591489470579368672387606467854641990488479128125841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G020082E0AtanH6_exact : hsum (-q11EdgeS003G020082E0AtanDown ^ 2) 6 0 = q11EdgeS003G020082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G020082E0AtanDown = N3.frac (-63407736629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63407736629 : Int) * (-63407736629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4020541064412628283641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E0AtanDown ^ 2) = (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) := pow_two q11EdgeS003G020082E0AtanDown
  have hBridge8 : (q11EdgeS003G020082E0AtanDown ^ 2) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082E0AtanDown ^ 2)) = N3.frac (-4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G020082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G020082E0AtanH5_exact : hsum (-q11EdgeS003G020082E0AtanDown ^ 2) 5 1 = q11EdgeS003G020082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G020082E0AtanDown = N3.frac (-63407736629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63407736629 : Int) * (-63407736629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4020541064412628283641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E0AtanDown ^ 2) = (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) := pow_two q11EdgeS003G020082E0AtanDown
  have hBridge8 : (q11EdgeS003G020082E0AtanDown ^ 2) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082E0AtanDown ^ 2)) = N3.frac (-4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4020541064412628283641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082E0AtanDown ^ 2)) * q11EdgeS003G020082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082E0AtanDown ^ 2)) * q11EdgeS003G020082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082E0AtanDown ^ 2)) * q11EdgeS003G020082E0AtanH6)) = q11EdgeS003G020082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082E0AtanDown ^ 2) 5 0 q11EdgeS003G020082E0AtanH6 q11EdgeS003G020082E0AtanH5 q11EdgeS003G020082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3dd298ba69f299ba : q11EdgeS003G020082E0AtanH4 = N3.frac (3288361134360516575889215) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G020082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E0AtanH4_exact : hsum (-q11EdgeS003G020082E0AtanDown ^ 2) 4 2 = q11EdgeS003G020082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G020082E0AtanDown = N3.frac (-63407736629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63407736629 : Int) * (-63407736629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4020541064412628283641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E0AtanDown ^ 2) = (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) := pow_two q11EdgeS003G020082E0AtanDown
  have hBridge8 : (q11EdgeS003G020082E0AtanDown ^ 2) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082E0AtanDown ^ 2)) = N3.frac (-4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082E0AtanH4 = N3.frac (3288361134360516575889215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3dd298ba69f299ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4020541064412628283641 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4020541064412628283641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082E0AtanDown ^ 2)) * q11EdgeS003G020082E0AtanH5) = N3.frac (-4020541064412628283641) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4020541064412628283641 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3288361134360516575889215 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082E0AtanDown ^ 2)) * q11EdgeS003G020082E0AtanH5)) = N3.frac (3288361134360516575889215) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3288361134360516575889215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3288361134360516575889215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082E0AtanDown ^ 2)) * q11EdgeS003G020082E0AtanH5)) = q11EdgeS003G020082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082E0AtanDown ^ 2) 4 1 q11EdgeS003G020082E0AtanH5 q11EdgeS003G020082E0AtanH4 q11EdgeS003G020082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_16a546ed0251bfd3 : q11EdgeS003G020082E0AtanH3 = N3.frac (8950494444157757162793952411662636784359392786959) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G020082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E0AtanH3_exact : hsum (-q11EdgeS003G020082E0AtanDown ^ 2) 3 3 = q11EdgeS003G020082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G020082E0AtanDown = N3.frac (-63407736629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63407736629 : Int) * (-63407736629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4020541064412628283641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E0AtanDown ^ 2) = (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) := pow_two q11EdgeS003G020082E0AtanDown
  have hBridge8 : (q11EdgeS003G020082E0AtanDown ^ 2) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082E0AtanDown ^ 2)) = N3.frac (-4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082E0AtanH3 = N3.frac (8950494444157757162793952411662636784359392786959) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_16a546ed0251bfd3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082E0AtanH4 = N3.frac (3288361134360516575889215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3dd298ba69f299ba
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4020541064412628283641 : Int) * (3288361134360516575889215 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-13220990975314949084478212967052057108812831815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082E0AtanDown ^ 2)) * q11EdgeS003G020082E0AtanH4) = N3.frac (-13220990975314949084478212967052057108812831815) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-13220990975314949084478212967052057108812831815 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8950494444157757162793952411662636784359392786959 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082E0AtanDown ^ 2)) * q11EdgeS003G020082E0AtanH4)) = N3.frac (8950494444157757162793952411662636784359392786959) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8950494444157757162793952411662636784359392786959 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8950494444157757162793952411662636784359392786959 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082E0AtanDown ^ 2)) * q11EdgeS003G020082E0AtanH4)) = q11EdgeS003G020082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082E0AtanDown ^ 2) 3 2 q11EdgeS003G020082E0AtanH4 q11EdgeS003G020082E0AtanH3 q11EdgeS003G020082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5e94d0b356f91435 : q11EdgeS003G020082E0AtanH2 = N3.frac (18951711721005776095132221548732558523625509880248648176591737909682459917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G020082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E0AtanH2_exact : hsum (-q11EdgeS003G020082E0AtanDown ^ 2) 2 4 = q11EdgeS003G020082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G020082E0AtanDown = N3.frac (-63407736629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63407736629 : Int) * (-63407736629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4020541064412628283641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E0AtanDown ^ 2) = (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) := pow_two q11EdgeS003G020082E0AtanDown
  have hBridge8 : (q11EdgeS003G020082E0AtanDown ^ 2) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082E0AtanDown ^ 2)) = N3.frac (-4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082E0AtanH2 = N3.frac (18951711721005776095132221548732558523625509880248648176591737909682459917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5e94d0b356f91435
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082E0AtanH3 = N3.frac (8950494444157757162793952411662636784359392786959) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_16a546ed0251bfd3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4020541064412628283641 : Int) * (8950494444157757162793952411662636784359392786959 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-35985830459533344727384340299871206113792838121532670863755847737837719 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082E0AtanDown ^ 2)) * q11EdgeS003G020082E0AtanH3) = N3.frac (-35985830459533344727384340299871206113792838121532670863755847737837719) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-35985830459533344727384340299871206113792838121532670863755847737837719 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18951711721005776095132221548732558523625509880248648176591737909682459917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082E0AtanDown ^ 2)) * q11EdgeS003G020082E0AtanH3)) = N3.frac (18951711721005776095132221548732558523625509880248648176591737909682459917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18951711721005776095132221548732558523625509880248648176591737909682459917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18951711721005776095132221548732558523625509880248648176591737909682459917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082E0AtanDown ^ 2)) * q11EdgeS003G020082E0AtanH3)) = q11EdgeS003G020082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082E0AtanDown ^ 2) 2 3 q11EdgeS003G020082E0AtanH3 q11EdgeS003G020082E0AtanH2 q11EdgeS003G020082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bf5ef4d50b1861e4 : q11EdgeS003G020082E0AtanH1 = N3.frac (9560776624506079689354498035499552470144542347132288897794497836069234037040688238350036488853083) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G020082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E0AtanH1_exact : hsum (-q11EdgeS003G020082E0AtanDown ^ 2) 1 5 = q11EdgeS003G020082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G020082E0AtanDown = N3.frac (-63407736629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63407736629 : Int) * (-63407736629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4020541064412628283641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E0AtanDown ^ 2) = (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) := pow_two q11EdgeS003G020082E0AtanDown
  have hBridge8 : (q11EdgeS003G020082E0AtanDown ^ 2) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082E0AtanDown ^ 2)) = N3.frac (-4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082E0AtanH1 = N3.frac (9560776624506079689354498035499552470144542347132288897794497836069234037040688238350036488853083) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bf5ef4d50b1861e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082E0AtanH2 = N3.frac (18951711721005776095132221548732558523625509880248648176591737909682459917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5e94d0b356f91435
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4020541064412628283641 : Int) * (18951711721005776095132221548732558523625509880248648176591737909682459917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-76196135215213846451166302882606484410628447094015591615006292972421366383686118198874489317797 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082E0AtanDown ^ 2)) * q11EdgeS003G020082E0AtanH2) = N3.frac (-76196135215213846451166302882606484410628447094015591615006292972421366383686118198874489317797) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-76196135215213846451166302882606484410628447094015591615006292972421366383686118198874489317797 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9560776624506079689354498035499552470144542347132288897794497836069234037040688238350036488853083 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082E0AtanDown ^ 2)) * q11EdgeS003G020082E0AtanH2)) = N3.frac (9560776624506079689354498035499552470144542347132288897794497836069234037040688238350036488853083) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9560776624506079689354498035499552470144542347132288897794497836069234037040688238350036488853083 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9560776624506079689354498035499552470144542347132288897794497836069234037040688238350036488853083 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082E0AtanDown ^ 2)) * q11EdgeS003G020082E0AtanH2)) = q11EdgeS003G020082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082E0AtanDown ^ 2) 1 4 q11EdgeS003G020082E0AtanH2 q11EdgeS003G020082E0AtanH1 q11EdgeS003G020082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fbeb8f4b7cd38a3f : q11EdgeS003G020082E0AtanH0 = N3.frac (8699349399085936661157448872401426599971052927472505778526438829756087060941842104463369906767274942570612341463538200957) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G020082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E0AtanH0_exact : hsum (-q11EdgeS003G020082E0AtanDown ^ 2) 0 6 = q11EdgeS003G020082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G020082E0AtanDown = N3.frac (-63407736629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63407736629 : Int) * (-63407736629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4020541064412628283641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082E0AtanDown ^ 2) = (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) := pow_two q11EdgeS003G020082E0AtanDown
  have hBridge8 : (q11EdgeS003G020082E0AtanDown ^ 2) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082E0AtanDown ^ 2)) = N3.frac (-4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082E0AtanH0 = N3.frac (8699349399085936661157448872401426599971052927472505778526438829756087060941842104463369906767274942570612341463538200957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fbeb8f4b7cd38a3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082E0AtanH1 = N3.frac (9560776624506079689354498035499552470144542347132288897794497836069234037040688238350036488853083) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bf5ef4d50b1861e4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4020541064412628283641 : Int) * (9560776624506079689354498035499552470144542347132288897794497836069234037040688238350036488853083 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-38439495026503048957551060206421197443430053145911674557774715569444199105379320723857777916003949934665481666901315203 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082E0AtanDown ^ 2)) * q11EdgeS003G020082E0AtanH1) = N3.frac (-38439495026503048957551060206421197443430053145911674557774715569444199105379320723857777916003949934665481666901315203) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-38439495026503048957551060206421197443430053145911674557774715569444199105379320723857777916003949934665481666901315203 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8699349399085936661157448872401426599971052927472505778526438829756087060941842104463369906767274942570612341463538200957 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082E0AtanDown ^ 2)) * q11EdgeS003G020082E0AtanH1)) = N3.frac (8699349399085936661157448872401426599971052927472505778526438829756087060941842104463369906767274942570612341463538200957) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8699349399085936661157448872401426599971052927472505778526438829756087060941842104463369906767274942570612341463538200957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8699349399085936661157448872401426599971052927472505778526438829756087060941842104463369906767274942570612341463538200957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082E0AtanDown ^ 2)) * q11EdgeS003G020082E0AtanH1)) = q11EdgeS003G020082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082E0AtanDown ^ 2) 0 5 q11EdgeS003G020082E0AtanH1 q11EdgeS003G020082E0AtanH0 q11EdgeS003G020082E0AtanH1_exact hBridge33
theorem q11EdgeS003G020082E0AtanP0_exact : (q11EdgeS003G020082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G020082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G020082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_126d89158370ea64 : q11EdgeS003G020082E0AtanP1 = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G020082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E0AtanP1_exact : (q11EdgeS003G020082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G020082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G020082E0AtanP1 = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_126d89158370ea64
  have hBridge2 : q11EdgeS003G020082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082E0AtanDown = N3.frac (-63407736629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63407736629 : Int) * (-63407736629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4020541064412628283641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E0AtanDown ^ 2) = (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) := pow_two q11EdgeS003G020082E0AtanDown
  have hBridge10 : (q11EdgeS003G020082E0AtanDown ^ 2) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4020541064412628283641 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4020541064412628283641 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082E0AtanP0 * (q11EdgeS003G020082E0AtanDown ^ 2)) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4020541064412628283641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4020541064412628283641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082E0AtanP0 * (q11EdgeS003G020082E0AtanDown ^ 2)) = q11EdgeS003G020082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E0AtanDown ^ 2) 0 q11EdgeS003G020082E0AtanP0 q11EdgeS003G020082E0AtanP1 q11EdgeS003G020082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c5a848153a7e5104 : q11EdgeS003G020082E0AtanP2 = N3.frac (16164750450628230013263221968508517548216881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G020082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E0AtanP2_exact : (q11EdgeS003G020082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G020082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G020082E0AtanP2 = N3.frac (16164750450628230013263221968508517548216881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c5a848153a7e5104
  have hBridge2 : q11EdgeS003G020082E0AtanP1 = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_126d89158370ea64
  have hBridge3 : q11EdgeS003G020082E0AtanDown = N3.frac (-63407736629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63407736629 : Int) * (-63407736629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4020541064412628283641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E0AtanDown ^ 2) = (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) := pow_two q11EdgeS003G020082E0AtanDown
  have hBridge10 : (q11EdgeS003G020082E0AtanDown ^ 2) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4020541064412628283641 : Int) * (4020541064412628283641 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (16164750450628230013263221968508517548216881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082E0AtanP1 * (q11EdgeS003G020082E0AtanDown ^ 2)) = N3.frac (16164750450628230013263221968508517548216881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16164750450628230013263221968508517548216881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (16164750450628230013263221968508517548216881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082E0AtanP1 * (q11EdgeS003G020082E0AtanDown ^ 2)) = q11EdgeS003G020082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E0AtanDown ^ 2) 1 q11EdgeS003G020082E0AtanP1 q11EdgeS003G020082E0AtanP2 q11EdgeS003G020082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d29d56ccf6db1db0 : q11EdgeS003G020082E0AtanP3 = N3.frac (64991042982733336599889856425889975582785844987111445067052343721) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G020082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E0AtanP3_exact : (q11EdgeS003G020082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G020082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G020082E0AtanP3 = N3.frac (64991042982733336599889856425889975582785844987111445067052343721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d29d56ccf6db1db0
  have hBridge2 : q11EdgeS003G020082E0AtanP2 = N3.frac (16164750450628230013263221968508517548216881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c5a848153a7e5104
  have hBridge3 : q11EdgeS003G020082E0AtanDown = N3.frac (-63407736629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63407736629 : Int) * (-63407736629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4020541064412628283641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E0AtanDown ^ 2) = (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) := pow_two q11EdgeS003G020082E0AtanDown
  have hBridge10 : (q11EdgeS003G020082E0AtanDown ^ 2) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16164750450628230013263221968508517548216881 : Int) * (4020541064412628283641 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (64991042982733336599889856425889975582785844987111445067052343721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082E0AtanP2 * (q11EdgeS003G020082E0AtanDown ^ 2)) = N3.frac (64991042982733336599889856425889975582785844987111445067052343721) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64991042982733336599889856425889975582785844987111445067052343721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (64991042982733336599889856425889975582785844987111445067052343721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082E0AtanP2 * (q11EdgeS003G020082E0AtanDown ^ 2)) = q11EdgeS003G020082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E0AtanDown ^ 2) 2 q11EdgeS003G020082E0AtanP2 q11EdgeS003G020082E0AtanP3 q11EdgeS003G020082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a78c1025d746147c : q11EdgeS003G020082E0AtanP4 = N3.frac (261299157131085565279595019517360597783208716629252437558765860712128123892702613368161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G020082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E0AtanP4_exact : (q11EdgeS003G020082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G020082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G020082E0AtanP4 = N3.frac (261299157131085565279595019517360597783208716629252437558765860712128123892702613368161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a78c1025d746147c
  have hBridge2 : q11EdgeS003G020082E0AtanP3 = N3.frac (64991042982733336599889856425889975582785844987111445067052343721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d29d56ccf6db1db0
  have hBridge3 : q11EdgeS003G020082E0AtanDown = N3.frac (-63407736629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63407736629 : Int) * (-63407736629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4020541064412628283641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E0AtanDown ^ 2) = (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) := pow_two q11EdgeS003G020082E0AtanDown
  have hBridge10 : (q11EdgeS003G020082E0AtanDown ^ 2) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64991042982733336599889856425889975582785844987111445067052343721 : Int) * (4020541064412628283641 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (261299157131085565279595019517360597783208716629252437558765860712128123892702613368161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082E0AtanP3 * (q11EdgeS003G020082E0AtanDown ^ 2)) = N3.frac (261299157131085565279595019517360597783208716629252437558765860712128123892702613368161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (261299157131085565279595019517360597783208716629252437558765860712128123892702613368161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (261299157131085565279595019517360597783208716629252437558765860712128123892702613368161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082E0AtanP3 * (q11EdgeS003G020082E0AtanDown ^ 2)) = q11EdgeS003G020082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E0AtanDown ^ 2) 3 q11EdgeS003G020082E0AtanP3 q11EdgeS003G020082E0AtanP4 q11EdgeS003G020082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6eccaa312303f3d0 : q11EdgeS003G020082E0AtanP5 = N3.frac (1050563991341937368828104219707859299465998414556416250979512824397204486119721888741137933662243495466554201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G020082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E0AtanP5_exact : (q11EdgeS003G020082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G020082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G020082E0AtanP5 = N3.frac (1050563991341937368828104219707859299465998414556416250979512824397204486119721888741137933662243495466554201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6eccaa312303f3d0
  have hBridge2 : q11EdgeS003G020082E0AtanP4 = N3.frac (261299157131085565279595019517360597783208716629252437558765860712128123892702613368161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a78c1025d746147c
  have hBridge3 : q11EdgeS003G020082E0AtanDown = N3.frac (-63407736629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63407736629 : Int) * (-63407736629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4020541064412628283641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E0AtanDown ^ 2) = (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) := pow_two q11EdgeS003G020082E0AtanDown
  have hBridge10 : (q11EdgeS003G020082E0AtanDown ^ 2) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (261299157131085565279595019517360597783208716629252437558765860712128123892702613368161 : Int) * (4020541064412628283641 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1050563991341937368828104219707859299465998414556416250979512824397204486119721888741137933662243495466554201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082E0AtanP4 * (q11EdgeS003G020082E0AtanDown ^ 2)) = N3.frac (1050563991341937368828104219707859299465998414556416250979512824397204486119721888741137933662243495466554201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1050563991341937368828104219707859299465998414556416250979512824397204486119721888741137933662243495466554201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1050563991341937368828104219707859299465998414556416250979512824397204486119721888741137933662243495466554201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082E0AtanP4 * (q11EdgeS003G020082E0AtanDown ^ 2)) = q11EdgeS003G020082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E0AtanDown ^ 2) 4 q11EdgeS003G020082E0AtanP4 q11EdgeS003G020082E0AtanP5 q11EdgeS003G020082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_14a08932e752fbee : q11EdgeS003G020082E0AtanP6 = N3.frac (4223835667983492073291968573450386616779243446659942435376902761209217945034726591489470579368672387606467854641990488479128125841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G020082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E0AtanP6_exact : (q11EdgeS003G020082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G020082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G020082E0AtanP6 = N3.frac (4223835667983492073291968573450386616779243446659942435376902761209217945034726591489470579368672387606467854641990488479128125841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_14a08932e752fbee
  have hBridge2 : q11EdgeS003G020082E0AtanP5 = N3.frac (1050563991341937368828104219707859299465998414556416250979512824397204486119721888741137933662243495466554201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6eccaa312303f3d0
  have hBridge3 : q11EdgeS003G020082E0AtanDown = N3.frac (-63407736629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63407736629 : Int) * (-63407736629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4020541064412628283641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082E0AtanDown ^ 2) = (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanDown) := pow_two q11EdgeS003G020082E0AtanDown
  have hBridge10 : (q11EdgeS003G020082E0AtanDown ^ 2) = N3.frac (4020541064412628283641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1050563991341937368828104219707859299465998414556416250979512824397204486119721888741137933662243495466554201 : Int) * (4020541064412628283641 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4223835667983492073291968573450386616779243446659942435376902761209217945034726591489470579368672387606467854641990488479128125841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082E0AtanP5 * (q11EdgeS003G020082E0AtanDown ^ 2)) = N3.frac (4223835667983492073291968573450386616779243446659942435376902761209217945034726591489470579368672387606467854641990488479128125841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4223835667983492073291968573450386616779243446659942435376902761209217945034726591489470579368672387606467854641990488479128125841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4223835667983492073291968573450386616779243446659942435376902761209217945034726591489470579368672387606467854641990488479128125841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082E0AtanP5 * (q11EdgeS003G020082E0AtanDown ^ 2)) = q11EdgeS003G020082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082E0AtanDown ^ 2) 5 q11EdgeS003G020082E0AtanP5 q11EdgeS003G020082E0AtanP6 q11EdgeS003G020082E0AtanP5_exact hBridge19
def q11EdgeS003G020082E0AtanSeries : QI := ⟨((-2167265109098210010062629123708898619768006966506106541320112803432069559456132581819897919100165764878682502345863067101066346407975256222829232217635331501 : Rat) / (45045 * 2 ^ 507)), ((-2167265109079188565489897347161281756850129873064006525935145457732177184706218861470162208342511497116792717257341009775819845612264946171754125537668325971 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G020082E0AtanShifted : QI := ⟨((234256784659365650001989300123790900855541355938504732545103543402430050966879273744412206881811685764598207428946259562477095985184431231612272359996910111553591463064547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((234256784661179676320585085818903451668717662729320220555580284982122786374816903866288316916141166935730992446301231222281925927073331183653833072636815455343866939755549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G020082E0AtanPositive : QI := ⟨((2593059252748548952826505811137321945905675991315104408092830643566780674829370309586910651308942738275044987289764820341466757600725996868971139092721454093421382050984931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2593059252750362979154101223293169464402857677127746019382823903759999402268696786124551553021680945357110200365519471735088829405806177546025528865487666049155455350262813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G020082E0AtanValue : QI := ⟨((1584009521033 : Rat) / 1099511627776), ((1584009521035 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c26ae837bec37f46 : q11EdgeS003G020082E0AtanSeries.lo = N3.frac (-2167265109098210010062629123708898619768006966506106541320112803432069559456132581819897919100165764878682502345863067101066346407975256222829232217635331501) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_576520bafecca595 : q11EdgeS003G020082E0AtanSeries.hi = N3.frac (-2167265109079188565489897347161281756850129873064006525935145457732177184706218861470162208342511497116792717257341009775819845612264946171754125537668325971) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E0AtanSeries_exact : atser q11EdgeS003G020082E0AtanRatio = q11EdgeS003G020082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G020082E0AtanRatio q11EdgeS003G020082E0AtanDown q11EdgeS003G020082E0AtanUp q11EdgeS003G020082E0AtanH0 q11EdgeS003G020082E0AtanP6 q11EdgeS003G020082E0AtanSeries
    q11EdgeS003G020082E0AtanDown_exact q11EdgeS003G020082E0AtanUp_exact q11EdgeS003G020082E0AtanH0_exact q11EdgeS003G020082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082E0AtanDown = N3.frac (-63407736629) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G020082E0AtanUp = N3.frac (-126815473257) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G020082E0AtanH0 = N3.frac (8699349399085936661157448872401426599971052927472505778526438829756087060941842104463369906767274942570612341463538200957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fbeb8f4b7cd38a3f
  have hBridge7 : q11EdgeS003G020082E0AtanP6 = N3.frac (4223835667983492073291968573450386616779243446659942435376902761209217945034726591489470579368672387606467854641990488479128125841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_14a08932e752fbee
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-63407736629 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63407736628 rfl
  have hBridge11 : q11EdgeS003G020082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-63407736629 : Int) * (8699349399085936661157448872401426599971052927472505778526438829756087060941842104463369906767274942570612341463538200957 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-551606055540890485148447132402762684614839463048996085043485037030452936669794996845916464426103654354548487582777046652761931753953 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanH0) = N3.frac (-551606055540890485148447132402762684614839463048996085043485037030452936669794996845916464426103654354548487582777046652761931753953) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G020082E0AtanDown) = N3.frac (63407736629) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-63407736629) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (63407736629 : Int) * (4223835667983492073291968573450386616779243446659942435376902761209217945034726591489470579368672387606467854641990488479128125841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (267823859599673552903006308326286956394964620699687839666679502632496969025822541972187223323252819846735517424093987977807614966872497129989 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G020082E0AtanDown) * q11EdgeS003G020082E0AtanP6) = N3.frac (267823859599673552903006308326286956394964620699687839666679502632496969025822541972187223323252819846735517424093987977807614966872497129989) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (267823859599673552903006308326286956394964620699687839666679502632496969025822541972187223323252819846735517424093987977807614966872497129989 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (267823859599673552903006308326286956394964620699687839666679502632496969025822541972187223323252819846735517424093987977807614966872497129989 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G020082E0AtanDown) * q11EdgeS003G020082E0AtanP6) / (13 : Rat)) = N3.frac (267823859599673552903006308326286956394964620699687839666679502632496969025822541972187223323252819846735517424093987977807614966872497129989) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-551606055540890485148447132402762684614839463048996085043485037030452936669794996845916464426103654354548487582777046652761931753953 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (267823859599673552903006308326286956394964620699687839666679502632496969025822541972187223323252819846735517424093987977807614966872497129989 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2167265109098210010062629123708898619768006966506106541320112803432069559456132581819897919100165764878682502345863067101066346407975256222829232217635331501 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanH0) - (((-q11EdgeS003G020082E0AtanDown) * q11EdgeS003G020082E0AtanP6) / (13 : Rat))) = N3.frac (-2167265109098210010062629123708898619768006966506106541320112803432069559456132581819897919100165764878682502345863067101066346407975256222829232217635331501) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-551606055540890485148447132402762684614839463048996085043485037030452936669794996845916464426103654354548487582777046652761931753953 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (267823859599673552903006308326286956394964620699687839666679502632496969025822541972187223323252819846735517424093987977807614966872497129989 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2167265109096353990715603385987280786051305797898289436498663966703179470502889377824548968884298507421052360304325189965317375071289049451108805812524507731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanH0) + (((-q11EdgeS003G020082E0AtanDown) * q11EdgeS003G020082E0AtanP6) / (13 : Rat))) = N3.frac (-2167265109096353990715603385987280786051305797898289436498663966703179470502889377824548968884298507421052360304325189965317375071289049451108805812524507731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-126815473257 : Int) * 549755813888 - (-63407736629 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G020082E0AtanUp - q11EdgeS003G020082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-2167265109096353990715603385987280786051305797898289436498663966703179470502889377824548968884298507421052360304325189965317375071289049451108805812524507731 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2167265109079188565489897347161281756850129873064006525935145457732177184706218861470162208342511497116792717257341009775819845612264946171754125537668325971 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanH0) + (((-q11EdgeS003G020082E0AtanDown) * q11EdgeS003G020082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G020082E0AtanUp - q11EdgeS003G020082E0AtanDown)) = N3.frac (-2167265109079188565489897347161281756850129873064006525935145457732177184706218861470162208342511497116792717257341009775819845612264946171754125537668325971) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G020082E0AtanSeries.lo = N3.frac (-2167265109098210010062629123708898619768006966506106541320112803432069559456132581819897919100165764878682502345863067101066346407975256222829232217635331501) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c26ae837bec37f46
  have hBridge53 : q11EdgeS003G020082E0AtanSeries.hi = N3.frac (-2167265109079188565489897347161281756850129873064006525935145457732177184706218861470162208342511497116792717257341009775819845612264946171754125537668325971) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_576520bafecca595
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-2167265109098210010062629123708898619768006966506106541320112803432069559456132581819897919100165764878682502345863067101066346407975256222829232217635331501 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-2167265109098210010062629123708898619768006966506106541320112803432069559456132581819897919100165764878682502345863067101066346407975256222829232217635331501 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanH0) - (((-q11EdgeS003G020082E0AtanDown) * q11EdgeS003G020082E0AtanP6) / (13 : Rat))) = q11EdgeS003G020082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-2167265109079188565489897347161281756850129873064006525935145457732177184706218861470162208342511497116792717257341009775819845612264946171754125537668325971 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-2167265109079188565489897347161281756850129873064006525935145457732177184706218861470162208342511497116792717257341009775819845612264946171754125537668325971 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G020082E0AtanDown * q11EdgeS003G020082E0AtanH0) + (((-q11EdgeS003G020082E0AtanDown) * q11EdgeS003G020082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G020082E0AtanUp - q11EdgeS003G020082E0AtanDown)) = q11EdgeS003G020082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_fb34ac981a783b42 : q11EdgeS003G020082E0AtanShifted.lo = N3.frac (234256784659365650001989300123790900855541355938504732545103543402430050966879273744412206881811685764598207428946259562477095985184431231612272359996910111553591463064547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_212c053b92a94275 : q11EdgeS003G020082E0AtanShifted.hi = N3.frac (234256784661179676320585085818903451668717662729320220555580284982122786374816903866288316916141166935730992446301231222281925927073331183653833072636815455343866939755549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E0AtanShifted_exact : atanS q11EdgeS003G020082E0AtanReduced = q11EdgeS003G020082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G020082E0AtanReduced q11EdgeS003G020082E0AtanRatio q11EdgeS003G020082E0AtanIndex q11EdgeS003G020082E0AtanSeries q11EdgeS003G020082E0AtanShifted
    q11EdgeS003G020082E0AtanIndex_exact q11EdgeS003G020082E0AtanRatio_exact q11EdgeS003G020082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G020082E0AtanSeries.lo = N3.frac (-2167265109098210010062629123708898619768006966506106541320112803432069559456132581819897919100165764878682502345863067101066346407975256222829232217635331501) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c26ae837bec37f46
  have hBridge9 : q11EdgeS003G020082E0AtanSeries.hi = N3.frac (-2167265109079188565489897347161281756850129873064006525935145457732177184706218861470162208342511497116792717257341009775819845612264946171754125537668325971) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_576520bafecca595
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-2167265109098210010062629123708898619768006966506106541320112803432069559456132581819897919100165764878682502345863067101066346407975256222829232217635331501 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (234256784659365650001989300123790900855541355938504732545103543402430050966879273744412206881811685764598207428946259562477095985184431231612272359996910111553591463064547 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G020082E0AtanSeries.lo) = N3.frac (234256784659365650001989300123790900855541355938504732545103543402430050966879273744412206881811685764598207428946259562477095985184431231612272359996910111553591463064547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-2167265109079188565489897347161281756850129873064006525935145457732177184706218861470162208342511497116792717257341009775819845612264946171754125537668325971 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (234256784661179676320585085818903451668717662729320220555580284982122786374816903866288316916141166935730992446301231222281925927073331183653833072636815455343866939755549 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G020082E0AtanSeries.hi) = N3.frac (234256784661179676320585085818903451668717662729320220555580284982122786374816903866288316916141166935730992446301231222281925927073331183653833072636815455343866939755549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G020082E0AtanShifted.lo = N3.frac (234256784659365650001989300123790900855541355938504732545103543402430050966879273744412206881811685764598207428946259562477095985184431231612272359996910111553591463064547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fb34ac981a783b42
  have hBridge21 : q11EdgeS003G020082E0AtanShifted.hi = N3.frac (234256784661179676320585085818903451668717662729320220555580284982122786374816903866288316916141166935730992446301231222281925927073331183653833072636815455343866939755549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_212c053b92a94275
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (234256784659365650001989300123790900855541355938504732545103543402430050966879273744412206881811685764598207428946259562477095985184431231612272359996910111553591463064547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (234256784659365650001989300123790900855541355938504732545103543402430050966879273744412206881811685764598207428946259562477095985184431231612272359996910111553591463064547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G020082E0AtanSeries.lo) = q11EdgeS003G020082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (234256784661179676320585085818903451668717662729320220555580284982122786374816903866288316916141166935730992446301231222281925927073331183653833072636815455343866939755549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (234256784661179676320585085818903451668717662729320220555580284982122786374816903866288316916141166935730992446301231222281925927073331183653833072636815455343866939755549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G020082E0AtanSeries.hi) = q11EdgeS003G020082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G020082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3af043a94ba9c548 : q11EdgeS003G020082E0AtanPositive.lo = N3.frac (2593059252748548952826505811137321945905675991315104408092830643566780674829370309586910651308942738275044987289764820341466757600725996868971139092721454093421382050984931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2fcde06ab7eea97 : q11EdgeS003G020082E0AtanPositive.hi = N3.frac (2593059252750362979154101223293169464402857677127746019382823903759999402268696786124551553021680945357110200365519471735088829405806177546025528865487666049155455350262813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G020082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082E0AtanPositive_exact : atanP q11EdgeS003G020082E0AtanMagnitude = q11EdgeS003G020082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G020082E0AtanMagnitude q11EdgeS003G020082E0AtanReduced q11EdgeS003G020082E0AtanShifted q11EdgeS003G020082E0AtanPositive
    q11EdgeS003G020082E0AtanReduced_exact q11EdgeS003G020082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082E0AtanMagnitude = N3.frac (3004456602282025746769) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (1 : Int) * 393247049725000000000 < (3004456602282025746769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2611209552557025746768 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G020082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G020082E0AtanShifted.lo = N3.frac (234256784659365650001989300123790900855541355938504732545103543402430050966879273744412206881811685764598207428946259562477095985184431231612272359996910111553591463064547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fb34ac981a783b42
  have hBridge24 : q11EdgeS003G020082E0AtanShifted.hi = N3.frac (234256784661179676320585085818903451668717662729320220555580284982122786374816903866288316916141166935730992446301231222281925927073331183653833072636815455343866939755549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_212c053b92a94275
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (234256784661179676320585085818903451668717662729320220555580284982122786374816903866288316916141166935730992446301231222281925927073331183653833072636815455343866939755549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2593059252748548952826505811137321945905675991315104408092830643566780674829370309586910651308942738275044987289764820341466757600725996868971139092721454093421382050984931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082E0AtanShifted.hi) = N3.frac (2593059252748548952826505811137321945905675991315104408092830643566780674829370309586910651308942738275044987289764820341466757600725996868971139092721454093421382050984931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (234256784659365650001989300123790900855541355938504732545103543402430050966879273744412206881811685764598207428946259562477095985184431231612272359996910111553591463064547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2593059252750362979154101223293169464402857677127746019382823903759999402268696786124551553021680945357110200365519471735088829405806177546025528865487666049155455350262813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082E0AtanShifted.lo) = N3.frac (2593059252750362979154101223293169464402857677127746019382823903759999402268696786124551553021680945357110200365519471735088829405806177546025528865487666049155455350262813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G020082E0AtanPositive.lo = N3.frac (2593059252748548952826505811137321945905675991315104408092830643566780674829370309586910651308942738275044987289764820341466757600725996868971139092721454093421382050984931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3af043a94ba9c548
  have hBridge46 : q11EdgeS003G020082E0AtanPositive.hi = N3.frac (2593059252750362979154101223293169464402857677127746019382823903759999402268696786124551553021680945357110200365519471735088829405806177546025528865487666049155455350262813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b2fcde06ab7eea97
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2593059252748548952826505811137321945905675991315104408092830643566780674829370309586910651308942738275044987289764820341466757600725996868971139092721454093421382050984931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2593059252748548952826505811137321945905675991315104408092830643566780674829370309586910651308942738275044987289764820341466757600725996868971139092721454093421382050984931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082E0AtanShifted.hi) = q11EdgeS003G020082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2593059252750362979154101223293169464402857677127746019382823903759999402268696786124551553021680945357110200365519471735088829405806177546025528865487666049155455350262813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2593059252750362979154101223293169464402857677127746019382823903759999402268696786124551553021680945357110200365519471735088829405806177546025528865487666049155455350262813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082E0AtanShifted.lo) = q11EdgeS003G020082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G020082E0AtanValue_exact : atanI q11EdgeS003G020082E0AtanArgument = q11EdgeS003G020082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G020082E0AtanArgument q11EdgeS003G020082E0AtanMagnitude q11EdgeS003G020082E0AtanPositive q11EdgeS003G020082E0AtanValue
    q11EdgeS003G020082E0AtanMagnitude_exact q11EdgeS003G020082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082E0AtanArgument = N3.frac (3004456602282025746769) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (0 : Int) * 393247049725000000000 ≤ (3004456602282025746769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3004456602282025746769 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G020082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082E0AtanPositive.lo = N3.frac (2593059252748548952826505811137321945905675991315104408092830643566780674829370309586910651308942738275044987289764820341466757600725996868971139092721454093421382050984931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3af043a94ba9c548
  have hBridge10 : q11EdgeS003G020082E0AtanPositive.hi = N3.frac (2593059252750362979154101223293169464402857677127746019382823903759999402268696786124551553021680945357110200365519471735088829405806177546025528865487666049155455350262813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b2fcde06ab7eea97
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1584009521033 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2593059252748548952826505811137321945905675991315104408092830643566780674829370309586910651308942738275044987289764820341466757600725996868971139092721454093421382050984931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 233432685072896650235364809283262003925712090256946060807392961374680590218790921086605697480209080451129379983042338772162123083499316036654218045994151962030907857043456 rfl
  have hInt13 : (2593059252748548952826505811137321945905675991315104408092830643566780674829370309586910651308942738275044987289764820341466757600725996868971139092721454093421382050984931 : Int) * 1099511627776 < ((1584009521033 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1566492607074096886565710995081962651977591632448252345470376321778277745462954261099879914199726866312318992655213806230403688941762006352105346471381848037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G020082E0AtanPositive.lo) = N3.frac (1584009521033) 1099511627776 := root129_rdn_cert (1584009521033 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1584009521035 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2593059252750362979154101223293169464402857677127746019382823903759999402268696786124551553021680945357110200365519471735088829405806177546025528865487666049155455350262813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 428050433208854160859811464604541984295791755523696349644650961842852749533266116029332508749566778394957360749617268734860353482491865588439115271221542237953751030693887 rfl
  have hInt17 : (2593059252750362979154101223293169464402857677127746019382823903759999402268696786124551553021680945357110200365519471735088829405806177546025528865487666049155455350262813 : Int) * 1099511627776 ≤ (1584009521035 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1371874858938139375941264339760682671607511967181502056633118321310105586148479066157153102930369168368491011888638876267705458542769456800320449246154457762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G020082E0AtanPositive.hi) = N3.frac (1584009521035) 1099511627776 := root129_rup_cert (1584009521035 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G020082E0AtanValue.lo = N3.frac (1584009521033) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G020082E0AtanValue.hi = N3.frac (1584009521035) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1584009521033 : Int) * 1099511627776 = (1584009521033 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G020082E0AtanPositive.lo) = q11EdgeS003G020082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1584009521035 : Int) * 1099511627776 = (1584009521035 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G020082E0AtanPositive.hi) = q11EdgeS003G020082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G020082E0 : EV := ⟨⟨((71735063571 : Rat) / 549755813888), ((71735063865 : Rat) / 549755813888)⟩, ⟨((953001014291 : Rat) / 1099511627776), ((1906002029079 : Rat) / 2199023255552)⟩, ⟨((1584009521033 : Rat) / 1099511627776), ((1584009521035 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G020082E0AtU_exact : edge q11EdgeS003G020082E0U q11EdgeS003G020082Y = q11EdgeS003G020082E0 := by
  refine q11Edge082_exact q11EdgeS003G020082E0U q11EdgeS003G020082Y q11EdgeS003G020082E0LogArgument q11EdgeS003G020082E0AtanArgument q11EdgeS003G020082E0LogValue q11EdgeS003G020082E0AtanValue q11EdgeS003G020082E0
    q11EdgeS003G020082E0LogArgument_exact q11EdgeS003G020082E0AtanArgument_exact q11EdgeS003G020082E0LogValue_exact q11EdgeS003G020082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082E0U = N3.frac (3004456602282025746769) (1273591196524462405000) := rfl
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
  have hInt18 : (0 : Int) * 1273591196524462405000 ≤ (3004456602282025746769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3004456602282025746769 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G020082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254718239304892481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254718239304892480 rfl
  have hInt22 : (0 : Int) * 254718239304892481 ≤ (78649409945000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78649409945000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G020082E0LogValue.lo = N3.frac (953001014291) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G020082E0LogValue.hi = N3.frac (1906002029079) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (953001014291 : Int) * (1099511627776 : Int) = (953001014291 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E0LogValue.lo) = N3.frac (953001014291) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1906002029079 : Int) * (2199023255552 : Int) = (1906002029079 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E0LogValue.hi) = N3.frac (1906002029079) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G020082E0AtanValue.lo = N3.frac (1584009521033) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G020082E0AtanValue.hi = N3.frac (1584009521035) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((953001014291 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-146510613485 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E0LogValue.lo) - (1 : Rat)) = N3.frac (-146510613485) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (280065665922359034544973152256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3004456602282025746769 : Int) * (-146510613485 : Int) * (280065665922359034544973152256000 : Int) = (-88036955997879648629538289315993 : Int) * 1273591196524462405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E0LogValue.lo) - (1 : Rat))) = N3.frac (-88036955997879648629538289315993) (280065665922359034544973152256000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (78649409945000000 : Int) * (1584009521033 : Int) * (4376026030036859914765205504 : Int) = (1946584596507929951143515625 : Int) * 254718239304892481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G020082Y * q11EdgeS003G020082E0AtanValue.lo) = N3.frac (1946584596507929951143515625) (4376026030036859914765205504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (280065665922359034544973152256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (280065665922359034544973152256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-88036955997879648629538289315993 : Int) * 4376026030036859914765205504 + (1946584596507929951143515625 : Int) * 280065665922359034544973152256000) * (280065665922359034544973152256000 : Int) = (36544458178627868243646710684007 : Int) * 280065665922359034544973152256000 * 4376026030036859914765205504 := rfl
  have hBridge57 : ((q11EdgeS003G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082E0AtanValue.lo)) = N3.frac (36544458178627868243646710684007) (280065665922359034544973152256000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1906002029079 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-293021226473 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E0LogValue.hi) - (1 : Rat)) = N3.frac (-293021226473) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2800656659223590345449731522560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3004456602282025746769 : Int) * (-293021226473 : Int) * (2800656659223590345449731522560000 : Int) = (-880369558485581554961216097015737 : Int) * 1273591196524462405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E0LogValue.hi) - (1 : Rat))) = N3.frac (-880369558485581554961216097015737) (2800656659223590345449731522560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (78649409945000000 : Int) * (1584009521035 : Int) * (4376026030036859914765205504 : Int) = (1946584596510387745204296875 : Int) * 254718239304892481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G020082Y * q11EdgeS003G020082E0AtanValue.hi) = N3.frac (1946584596510387745204296875) (4376026030036859914765205504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2800656659223590345449731522560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2800656659223590345449731522560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-880369558485581554961216097015737 : Int) * 4376026030036859914765205504 + (1946584596510387745204296875 : Int) * 2800656659223590345449731522560000) * (2800656659223590345449731522560000 : Int) = (365444583281066601969533902984263 : Int) * 2800656659223590345449731522560000 * 4376026030036859914765205504 := rfl
  have hBridge77 : ((q11EdgeS003G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082E0AtanValue.hi)) = N3.frac (365444583281066601969533902984263) (2800656659223590345449731522560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (280065665922359034544973152256000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (143470127142 : Int) * 280065665922359034544973152256000 ≤ (36544458178627868243646710684007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185336199989184763295822807826432 rfl
  have hInt80 : (36544458178627868243646710684007 : Int) * 1099511627776 < ((143470127142 : Int)+1) * 280065665922359034544973152256000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94729465933174271249150344429567 rfl
  have hBridge81 : (rdn ((q11EdgeS003G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082E0AtanValue.lo))) = N3.frac (143470127142) 1099511627776 := root129_rdn_cert (143470127142 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2800656659223590345449731522560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((143470127730 : Int)-1) * 2800656659223590345449731522560000 < (365444583281066601969533902984263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1404601621347093739804630175449087 rfl
  have hInt84 : (365444583281066601969533902984263 : Int) * 1099511627776 ≤ (143470127730 : Int) * 2800656659223590345449731522560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1396055037876496605645101347110912 rfl
  have hBridge85 : (rup ((q11EdgeS003G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082E0AtanValue.hi))) = N3.frac (143470127730) 1099511627776 := root129_rup_cert (143470127730 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G020082E0.g.lo = N3.frac (71735063571) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (143470127142 : Int) * 549755813888 = (71735063571 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082E0AtanValue.lo))) = q11EdgeS003G020082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G020082E0.g.hi = N3.frac (71735063865) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (143470127730 : Int) * 549755813888 = (71735063865 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082E0AtanValue.hi))) = q11EdgeS003G020082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G020082E0.l.lo = N3.frac (953001014291) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (953001014291 : Int) * 1099511627776 = (953001014291 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E0LogValue.lo) = q11EdgeS003G020082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G020082E0.l.hi = N3.frac (1906002029079) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1906002029079 : Int) * 2199023255552 = (1906002029079 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082E0LogValue.hi) = q11EdgeS003G020082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G020082E0.a.lo = N3.frac (1584009521033) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1584009521033 : Int) * 1099511627776 = (1584009521033 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G020082E0AtanValue.lo = q11EdgeS003G020082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G020082E0.a.hi = N3.frac (1584009521035) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1584009521035 : Int) * 1099511627776 = (1584009521035 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G020082E0AtanValue.hi = q11EdgeS003G020082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G020082E0_exact : edge (q11EdgeS003G020082X) q11EdgeS003G020082Y = q11EdgeS003G020082E0 := by
  rw [q11EdgeS003G020082E0U_exact]
  exact q11EdgeS003G020082E0AtU_exact

end Li2Lean.P0.Q11Data
end
