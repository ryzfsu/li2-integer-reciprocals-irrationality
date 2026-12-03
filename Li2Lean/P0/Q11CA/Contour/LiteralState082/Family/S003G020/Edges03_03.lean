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
def q11EdgeS003G020082P03U : Rat := ((552115526113559185911 : Rat) / 318397799131115601250)
def q11EdgeS003G020082P03LogArgument : Rat := ((314496756807990794246639359576769060899921 : Rat) / 101377158491538238722314598391149001562500)
def q11EdgeS003G020082P03AtanArgument : Rat := ((552115526113559185911 : Rat) / 98311762431250000000)
theorem q11EdgeS003G020082P03U_exact : q11EdgeS003G020082X - pinnedEdge 3 = q11EdgeS003G020082P03U := by
  have hBridge1 : q11EdgeS003G020082X = N3.frac (3004456602282025746769) (1273591196524462405000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (318397799131115601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004456602282025746769 : Int) * 32 - (20 : Int) * 1273591196524462405000) * (318397799131115601250 : Int) = (552115526113559185911 : Int) * 1273591196524462405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G020082X - pinnedEdge 3) = N3.frac (552115526113559185911) (318397799131115601250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G020082P03U = N3.frac (552115526113559185911) (318397799131115601250) := rfl
  have hInt9 : (318397799131115601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (318397799131115601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (552115526113559185911 : Int) * 318397799131115601250 = (552115526113559185911 : Int) * 318397799131115601250 := rfl
  have hBridge12 : (q11EdgeS003G020082X - pinnedEdge 3) = q11EdgeS003G020082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G020082P03LogArgument_exact : q11EdgeS003G020082P03U ^ 2 + q11EdgeS003G020082Y ^ 2 = q11EdgeS003G020082P03LogArgument := by
  have hBridge1 : q11EdgeS003G020082P03U = N3.frac (552115526113559185911) (318397799131115601250) := rfl
  have hInt2 : (318397799131115601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (318397799131115601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (101377158491538238722314598391149001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (552115526113559185911 : Int) * (552115526113559185911 : Int) * (101377158491538238722314598391149001562500 : Int) = (304831554175652255335662797076769060899921 : Int) * 318397799131115601250 * 318397799131115601250 := rfl
  have hBridge6 : (q11EdgeS003G020082P03U * q11EdgeS003G020082P03U) = N3.frac (304831554175652255335662797076769060899921) (101377158491538238722314598391149001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P03U ^ 2) = (q11EdgeS003G020082P03U * q11EdgeS003G020082P03U) := pow_two q11EdgeS003G020082P03U
  have hBridge8 : (q11EdgeS003G020082P03U ^ 2) = N3.frac (304831554175652255335662797076769060899921) (101377158491538238722314598391149001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
  have hInt10 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64881381434584472782281342970335361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (78649409945000000 : Int) * (78649409945000000 : Int) * (64881381434584472782281342970335361 : Int) = (6185729684696664903025000000000000 : Int) * 254718239304892481 * 254718239304892481 := rfl
  have hBridge14 : (q11EdgeS003G020082Y * q11EdgeS003G020082Y) = N3.frac (6185729684696664903025000000000000) (64881381434584472782281342970335361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G020082Y ^ 2) = (q11EdgeS003G020082Y * q11EdgeS003G020082Y) := pow_two q11EdgeS003G020082Y
  have hBridge16 : (q11EdgeS003G020082Y ^ 2) = N3.frac (6185729684696664903025000000000000) (64881381434584472782281342970335361) := hBridge15.trans hBridge14
  have hInt17 : (101377158491538238722314598391149001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64881381434584472782281342970335361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101377158491538238722314598391149001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((304831554175652255335662797076769060899921 : Int) * 64881381434584472782281342970335361 + (6185729684696664903025000000000000 : Int) * 101377158491538238722314598391149001562500) * (101377158491538238722314598391149001562500 : Int) = (314496756807990794246639359576769060899921 : Int) * 101377158491538238722314598391149001562500 * 64881381434584472782281342970335361 := rfl
  have hBridge21 : ((q11EdgeS003G020082P03U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = N3.frac (314496756807990794246639359576769060899921) (101377158491538238722314598391149001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G020082P03LogArgument = N3.frac (314496756807990794246639359576769060899921) (101377158491538238722314598391149001562500) := rfl
  have hInt23 : (101377158491538238722314598391149001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (101377158491538238722314598391149001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (314496756807990794246639359576769060899921 : Int) * 101377158491538238722314598391149001562500 = (314496756807990794246639359576769060899921 : Int) * 101377158491538238722314598391149001562500 := rfl
  have hBridge26 : ((q11EdgeS003G020082P03U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = q11EdgeS003G020082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G020082P03AtanArgument_exact : q11EdgeS003G020082P03U / q11EdgeS003G020082Y = q11EdgeS003G020082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G020082P03U = N3.frac (552115526113559185911) (318397799131115601250) := rfl
  have hBridge2 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
  have hInt3 : (318397799131115601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98311762431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78649409945000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (552115526113559185911 : Int) * 254718239304892481 * (98311762431250000000 : Int) = (552115526113559185911 : Int) * 318397799131115601250 * (78649409945000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G020082P03U / q11EdgeS003G020082Y) = N3.frac (552115526113559185911) (98311762431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G020082P03AtanArgument = N3.frac (552115526113559185911) (98311762431250000000) := rfl
  have hInt10 : (98311762431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (98311762431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (552115526113559185911 : Int) * 98311762431250000000 = (552115526113559185911 : Int) * 98311762431250000000 := rfl
  have hBridge13 : (q11EdgeS003G020082P03U / q11EdgeS003G020082Y) = q11EdgeS003G020082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G020082P03LogK : Int := 2
def q11EdgeS003G020082P03LogDown : Rat := ((106592317661 : Rat) / 137438953472)
def q11EdgeS003G020082P03LogUp : Rat := ((852738541289 : Rat) / 1099511627776)
def q11EdgeS003G020082P03LogY : Rat := ((-30846635811 : Rat) / 244031271133)
theorem q11EdgeS003G020082P03LogK_exact : logRed q11EdgeS003G020082P03LogArgument = q11EdgeS003G020082P03LogK := by
  have hBridge1 : q11EdgeS003G020082P03LogArgument = N3.frac (314496756807990794246639359576769060899921) (101377158491538238722314598391149001562500) := rfl
  have hInt2 : (101377158491538238722314598391149001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-41296366806998999188901848067599876059019 : Int) * 314496756807990794246639359576769060899921 + (128111436757604484947445807967802410647071 : Int) * 101377158491538238722314598391149001562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G020082P03LogArgument.num = (314496756807990794246639359576769060899921 : Int) ∧ q11EdgeS003G020082P03LogArgument.den = (101377158491538238722314598391149001562500 : Nat) := N3.canonical hInt2 (-41296366806998999188901848067599876059019) (128111436757604484947445807967802410647071) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 314496756807990794246639359576769060899921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (314496756807990794246639359576769060899921 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 314496756807990794246639359576769060899921 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 101377158491538238722314598391149001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (101377158491538238722314598391149001562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 101377158491538238722314598391149001562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (101377158491538238722314598391149001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (202754316983076477444629196782298003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (314496756807990794246639359576769060899921 : Int) * 1 * (202754316983076477444629196782298003125000 : Int) = (314496756807990794246639359576769060899921 : Int) * 101377158491538238722314598391149001562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G020082P03LogArgument / pow2z (1 : Int)) = N3.frac (314496756807990794246639359576769060899921) (202754316983076477444629196782298003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (202754316983076477444629196782298003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202754316983076477444629196782298003124999 rfl
  have hInt41 : (4 : Int) * 202754316983076477444629196782298003125000 < (314496756807990794246639359576769060899921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132473002491666472961401291601115170199762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G020082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G020082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G020082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 314496756807990794246639359576769060899921 : Int) - (Nat.log2 101377158491538238722314598391149001562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G020082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G020082P03LogDown_exact : rdn (q11EdgeS003G020082P03LogArgument / pow2z q11EdgeS003G020082P03LogK) = q11EdgeS003G020082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G020082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G020082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P03LogArgument = N3.frac (314496756807990794246639359576769060899921) (101377158491538238722314598391149001562500) := rfl
  have hInt10 : (101377158491538238722314598391149001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (405508633966152954889258393564596006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (314496756807990794246639359576769060899921 : Int) * 1 * (405508633966152954889258393564596006250000 : Int) = (314496756807990794246639359576769060899921 : Int) * 101377158491538238722314598391149001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P03LogArgument / pow2z q11EdgeS003G020082P03LogK) = N3.frac (314496756807990794246639359576769060899921) (405508633966152954889258393564596006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (405508633966152954889258393564596006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (852738541288 : Int) * 405508633966152954889258393564596006250000 ≤ (314496756807990794246639359576769060899921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239967348788467757499719614251483089805696 rfl
  have hInt18 : (314496756807990794246639359576769060899921 : Int) * 1099511627776 < ((852738541288 : Int)+1) * 405508633966152954889258393564596006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165541285177685197389538779313112916444303 rfl
  have hBridge19 : (rdn (q11EdgeS003G020082P03LogArgument / pow2z q11EdgeS003G020082P03LogK)) = N3.frac (852738541288) 1099511627776 := root129_rdn_cert (852738541288 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082P03LogDown = N3.frac (106592317661) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (852738541288 : Int) * 137438953472 = (106592317661 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G020082P03LogArgument / pow2z q11EdgeS003G020082P03LogK)) = q11EdgeS003G020082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082P03LogUp_exact : rup (q11EdgeS003G020082P03LogArgument / pow2z q11EdgeS003G020082P03LogK) = q11EdgeS003G020082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G020082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G020082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P03LogArgument = N3.frac (314496756807990794246639359576769060899921) (101377158491538238722314598391149001562500) := rfl
  have hInt10 : (101377158491538238722314598391149001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (405508633966152954889258393564596006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (314496756807990794246639359576769060899921 : Int) * 1 * (405508633966152954889258393564596006250000 : Int) = (314496756807990794246639359576769060899921 : Int) * 101377158491538238722314598391149001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P03LogArgument / pow2z q11EdgeS003G020082P03LogK) = N3.frac (314496756807990794246639359576769060899921) (405508633966152954889258393564596006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (405508633966152954889258393564596006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((852738541289 : Int)-1) * 405508633966152954889258393564596006250000 < (314496756807990794246639359576769060899921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239967348788467757499719614251483089805695 rfl
  have hInt18 : (314496756807990794246639359576769060899921 : Int) * 1099511627776 ≤ (852738541289 : Int) * 405508633966152954889258393564596006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165541285177685197389538779313112916444304 rfl
  have hBridge19 : (rup (q11EdgeS003G020082P03LogArgument / pow2z q11EdgeS003G020082P03LogK)) = N3.frac (852738541289) 1099511627776 := root129_rup_cert (852738541289 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082P03LogUp = N3.frac (852738541289) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (852738541289 : Int) * 1099511627776 = (852738541289 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G020082P03LogArgument / pow2z q11EdgeS003G020082P03LogK)) = q11EdgeS003G020082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082P03LogY_exact : logCoordinate q11EdgeS003G020082P03LogDown = q11EdgeS003G020082P03LogY := by
  have hBridge1 : q11EdgeS003G020082P03LogDown = N3.frac (106592317661) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((106592317661 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-30846635811 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G020082P03LogDown - (1 : Rat)) = N3.frac (-30846635811) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((106592317661 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (244031271133 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G020082P03LogDown + (1 : Rat)) = N3.frac (244031271133) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-30846635811 : Int) * 137438953472 * (244031271133 : Int) = (-30846635811 : Int) * 137438953472 * (244031271133 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G020082P03LogDown - (1 : Rat)) / (q11EdgeS003G020082P03LogDown + (1 : Rat))) = N3.frac (-30846635811) (244031271133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G020082P03LogDown = ((q11EdgeS003G020082P03LogDown - (1 : Rat)) / (q11EdgeS003G020082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G020082P03LogDown = N3.frac (-30846635811) (244031271133) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G020082P03LogY = N3.frac (-30846635811) (244031271133) := rfl
  have hInt23 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-30846635811 : Int) * 244031271133 = (-30846635811 : Int) * 244031271133 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G020082P03LogDown = q11EdgeS003G020082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G020082P03LogH0 : Rat := ((289897712788693333981565072773207063786217783908076034651114109522723525994887041304973895680317880192856761711205868 : Rat) / 288347075279156439699186391421672297590257005501562932297826622177166641116594639704984375960814046157745297884517865)
def q11EdgeS003G020082P03LogH1 : Rat := ((4888953739836656937347122971541877050655031846748869528991055174327733598268156151159711928129 : Rat) / 14525993355766022526698167320368178912333475934195982282680007827314164283336196131924078496355)
def q11EdgeS003G020082P03LogH2 : Rat := ((16449541870934993693498800762401658677012987900433396404059648241397088 : Rat) / 81308064351684358326986360915238617019996326766075148022500491310631065)
def q11EdgeS003G020082P03LogH3 : Rat := ((39501008870962205028547990562644597093089043175 : Rat) / 273069159541923095161221199111635997042312471517)
def q11EdgeS003G020082P03LogH4 : Rat := ((663627508666373558790068 : Rat) / 5895574867787988151265211)
def q11EdgeS003G020082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082P03LogP1 : Rat := ((951514940856467627721 : Rat) / 59551261290787759103689)
def q11EdgeS003G020082P03LogP2 : Rat := ((905380682673087087539316100814037447653841 : Rat) / 3546352721323676560535340248203064896653408721)
def q11EdgeS003G020082P03LogP3 : Rat := ((861483246726270745188185494143537913345035989652682918463726361 : Rat) / 211189777536842489161003534844775628623367082509286098759741535871769)
def q11EdgeS003G020082P03LogP4 : Rat := ((819714180557585217176525653749346934889847174296858649810238322462979926195362053281 : Rat) / 12576617624039846343461616727591496893795217259044140504484855261743865180377658988678855841)
def q11EdgeS003G020082P03LogP5 : Rat := ((779970290032458524098027248823248132146498659138355056180935662809496899552495395638932921106281674602601 : Rat) / 748953442283523219997886730965382591143524689614449174799549667992640626276869194038920457041075444565572202297449)
def q11EdgeS003G020082P03LogP6 : Rat := ((742153384390036674606583036005980326120151259433368389209233979231530319080455258740885878099120549240339331117044933886302321 : Rat) / 44601122136061020428274365408741987041664714754482399526959786061886030665181797368967616664228499862947144578643726063518462210811189361)
theorem q11EdgeS003G020082P03LogH6_exact : hsum (q11EdgeS003G020082P03LogY ^ 2) 6 0 = q11EdgeS003G020082P03LogH6 := by
  have hBridge1 : q11EdgeS003G020082P03LogY = N3.frac (-30846635811) (244031271133) := rfl
  have hInt2 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30846635811 : Int) * (-30846635811 : Int) * (59551261290787759103689 : Int) = (951514940856467627721 : Int) * 244031271133 * 244031271133 := rfl
  have hBridge6 : (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) = N3.frac (951514940856467627721) (59551261290787759103689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P03LogY ^ 2) = (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) := pow_two q11EdgeS003G020082P03LogY
  have hBridge8 : (q11EdgeS003G020082P03LogY ^ 2) = N3.frac (951514940856467627721) (59551261290787759103689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G020082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G020082P03LogH5_exact : hsum (q11EdgeS003G020082P03LogY ^ 2) 5 1 = q11EdgeS003G020082P03LogH5 := by
  have hBridge1 : q11EdgeS003G020082P03LogY = N3.frac (-30846635811) (244031271133) := rfl
  have hInt2 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30846635811 : Int) * (-30846635811 : Int) * (59551261290787759103689 : Int) = (951514940856467627721 : Int) * 244031271133 * 244031271133 := rfl
  have hBridge6 : (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) = N3.frac (951514940856467627721) (59551261290787759103689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P03LogY ^ 2) = (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) := pow_two q11EdgeS003G020082P03LogY
  have hBridge8 : (q11EdgeS003G020082P03LogY ^ 2) = N3.frac (951514940856467627721) (59551261290787759103689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (951514940856467627721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 59551261290787759103689 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G020082P03LogY ^ 2) * q11EdgeS003G020082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082P03LogY ^ 2) * q11EdgeS003G020082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082P03LogY ^ 2) * q11EdgeS003G020082P03LogH6)) = q11EdgeS003G020082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P03LogY ^ 2) 5 0 q11EdgeS003G020082P03LogH6 q11EdgeS003G020082P03LogH5 q11EdgeS003G020082P03LogH6_exact hBridge32
theorem q11EdgeS003G020082P03LogH4_exact : hsum (q11EdgeS003G020082P03LogY ^ 2) 4 2 = q11EdgeS003G020082P03LogH4 := by
  have hBridge1 : q11EdgeS003G020082P03LogY = N3.frac (-30846635811) (244031271133) := rfl
  have hInt2 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30846635811 : Int) * (-30846635811 : Int) * (59551261290787759103689 : Int) = (951514940856467627721 : Int) * 244031271133 * 244031271133 := rfl
  have hBridge6 : (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) = N3.frac (951514940856467627721) (59551261290787759103689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P03LogY ^ 2) = (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) := pow_two q11EdgeS003G020082P03LogY
  have hBridge8 : (q11EdgeS003G020082P03LogY ^ 2) = N3.frac (951514940856467627721) (59551261290787759103689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P03LogH4 = N3.frac (663627508666373558790068) (5895574867787988151265211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (655063874198665350140579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (951514940856467627721 : Int) * (1 : Int) * (655063874198665350140579 : Int) = (951514940856467627721 : Int) * 59551261290787759103689 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G020082P03LogY ^ 2) * q11EdgeS003G020082P03LogH5) = N3.frac (951514940856467627721) (655063874198665350140579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (655063874198665350140579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5895574867787988151265211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 655063874198665350140579 + (951514940856467627721 : Int) * 9) * (5895574867787988151265211 : Int) = (663627508666373558790068 : Int) * 9 * 655063874198665350140579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082P03LogY ^ 2) * q11EdgeS003G020082P03LogH5)) = N3.frac (663627508666373558790068) (5895574867787988151265211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5895574867787988151265211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5895574867787988151265211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (663627508666373558790068 : Int) * 5895574867787988151265211 = (663627508666373558790068 : Int) * 5895574867787988151265211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082P03LogY ^ 2) * q11EdgeS003G020082P03LogH5)) = q11EdgeS003G020082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P03LogY ^ 2) 4 1 q11EdgeS003G020082P03LogH5 q11EdgeS003G020082P03LogH4 q11EdgeS003G020082P03LogH5_exact hBridge32
theorem q11EdgeS003G020082P03LogH3_exact : hsum (q11EdgeS003G020082P03LogY ^ 2) 3 3 = q11EdgeS003G020082P03LogH3 := by
  have hBridge1 : q11EdgeS003G020082P03LogY = N3.frac (-30846635811) (244031271133) := rfl
  have hInt2 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30846635811 : Int) * (-30846635811 : Int) * (59551261290787759103689 : Int) = (951514940856467627721 : Int) * 244031271133 * 244031271133 := rfl
  have hBridge6 : (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) = N3.frac (951514940856467627721) (59551261290787759103689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P03LogY ^ 2) = (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) := pow_two q11EdgeS003G020082P03LogY
  have hBridge8 : (q11EdgeS003G020082P03LogY ^ 2) = N3.frac (951514940856467627721) (59551261290787759103689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P03LogH3 = N3.frac (39501008870962205028547990562644597093089043175) (273069159541923095161221199111635997042312471517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P03LogH4 = N3.frac (663627508666373558790068) (5895574867787988151265211) := rfl
  have hInt19 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5895574867787988151265211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39009879934560442165888742730233713863187495931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (951514940856467627721 : Int) * (663627508666373558790068 : Int) * (39009879934560442165888742730233713863187495931 : Int) = (70161276628823266094178261772983318557363892 : Int) * 59551261290787759103689 * 5895574867787988151265211 := rfl
  have hBridge23 : ((q11EdgeS003G020082P03LogY ^ 2) * q11EdgeS003G020082P03LogH4) = N3.frac (70161276628823266094178261772983318557363892) (39009879934560442165888742730233713863187495931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39009879934560442165888742730233713863187495931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (273069159541923095161221199111635997042312471517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39009879934560442165888742730233713863187495931 + (70161276628823266094178261772983318557363892 : Int) * 7) * (273069159541923095161221199111635997042312471517 : Int) = (39501008870962205028547990562644597093089043175 : Int) * 7 * 39009879934560442165888742730233713863187495931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082P03LogY ^ 2) * q11EdgeS003G020082P03LogH4)) = N3.frac (39501008870962205028547990562644597093089043175) (273069159541923095161221199111635997042312471517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (273069159541923095161221199111635997042312471517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (273069159541923095161221199111635997042312471517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39501008870962205028547990562644597093089043175 : Int) * 273069159541923095161221199111635997042312471517 = (39501008870962205028547990562644597093089043175 : Int) * 273069159541923095161221199111635997042312471517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082P03LogY ^ 2) * q11EdgeS003G020082P03LogH4)) = q11EdgeS003G020082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P03LogY ^ 2) 3 2 q11EdgeS003G020082P03LogH4 q11EdgeS003G020082P03LogH3 q11EdgeS003G020082P03LogH4_exact hBridge32
theorem q11EdgeS003G020082P03LogH2_exact : hsum (q11EdgeS003G020082P03LogY ^ 2) 2 4 = q11EdgeS003G020082P03LogH2 := by
  have hBridge1 : q11EdgeS003G020082P03LogY = N3.frac (-30846635811) (244031271133) := rfl
  have hInt2 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30846635811 : Int) * (-30846635811 : Int) * (59551261290787759103689 : Int) = (951514940856467627721 : Int) * 244031271133 * 244031271133 := rfl
  have hBridge6 : (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) = N3.frac (951514940856467627721) (59551261290787759103689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P03LogY ^ 2) = (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) := pow_two q11EdgeS003G020082P03LogY
  have hBridge8 : (q11EdgeS003G020082P03LogY ^ 2) = N3.frac (951514940856467627721) (59551261290787759103689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P03LogH2 = N3.frac (16449541870934993693498800762401658677012987900433396404059648241397088) (81308064351684358326986360915238617019996326766075148022500491310631065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P03LogH3 = N3.frac (39501008870962205028547990562644597093089043175) (273069159541923095161221199111635997042312471517) := rfl
  have hInt19 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (273069159541923095161221199111635997042312471517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16261612870336871665397272183047723403999265353215029604500098262126213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (951514940856467627721 : Int) * (39501008870962205028547990562644597093089043175 : Int) * (16261612870336871665397272183047723403999265353215029604500098262126213 : Int) = (37585800119624405620305715870787054602744509443673359911909995854175 : Int) * 59551261290787759103689 * 273069159541923095161221199111635997042312471517 := rfl
  have hBridge23 : ((q11EdgeS003G020082P03LogY ^ 2) * q11EdgeS003G020082P03LogH3) = N3.frac (37585800119624405620305715870787054602744509443673359911909995854175) (16261612870336871665397272183047723403999265353215029604500098262126213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16261612870336871665397272183047723403999265353215029604500098262126213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (81308064351684358326986360915238617019996326766075148022500491310631065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16261612870336871665397272183047723403999265353215029604500098262126213 + (37585800119624405620305715870787054602744509443673359911909995854175 : Int) * 5) * (81308064351684358326986360915238617019996326766075148022500491310631065 : Int) = (16449541870934993693498800762401658677012987900433396404059648241397088 : Int) * 5 * 16261612870336871665397272183047723403999265353215029604500098262126213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082P03LogY ^ 2) * q11EdgeS003G020082P03LogH3)) = N3.frac (16449541870934993693498800762401658677012987900433396404059648241397088) (81308064351684358326986360915238617019996326766075148022500491310631065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81308064351684358326986360915238617019996326766075148022500491310631065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81308064351684358326986360915238617019996326766075148022500491310631065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16449541870934993693498800762401658677012987900433396404059648241397088 : Int) * 81308064351684358326986360915238617019996326766075148022500491310631065 = (16449541870934993693498800762401658677012987900433396404059648241397088 : Int) * 81308064351684358326986360915238617019996326766075148022500491310631065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082P03LogY ^ 2) * q11EdgeS003G020082P03LogH3)) = q11EdgeS003G020082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P03LogY ^ 2) 2 3 q11EdgeS003G020082P03LogH3 q11EdgeS003G020082P03LogH2 q11EdgeS003G020082P03LogH3_exact hBridge32
theorem q11EdgeS003G020082P03LogH1_exact : hsum (q11EdgeS003G020082P03LogY ^ 2) 1 5 = q11EdgeS003G020082P03LogH1 := by
  have hBridge1 : q11EdgeS003G020082P03LogY = N3.frac (-30846635811) (244031271133) := rfl
  have hInt2 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30846635811 : Int) * (-30846635811 : Int) * (59551261290787759103689 : Int) = (951514940856467627721 : Int) * 244031271133 * 244031271133 := rfl
  have hBridge6 : (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) = N3.frac (951514940856467627721) (59551261290787759103689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P03LogY ^ 2) = (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) := pow_two q11EdgeS003G020082P03LogY
  have hBridge8 : (q11EdgeS003G020082P03LogY ^ 2) = N3.frac (951514940856467627721) (59551261290787759103689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P03LogH1 = N3.frac (4888953739836656937347122971541877050655031846748869528991055174327733598268156151159711928129) (14525993355766022526698167320368178912333475934195982282680007827314164283336196131924078496355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P03LogH2 = N3.frac (16449541870934993693498800762401658677012987900433396404059648241397088) (81308064351684358326986360915238617019996326766075148022500491310631065) := rfl
  have hInt19 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81308064351684358326986360915238617019996326766075148022500491310631065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4841997785255340842232722440122726304111158644731994094226669275771388094445398710641359498785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (951514940856467627721 : Int) * (16449541870934993693498800762401658677012987900433396404059648241397088 : Int) * (4841997785255340842232722440122726304111158644731994094226669275771388094445398710641359498785 : Int) = (15651984860438698371466843806383582181291067338958478254795299518781834607585813506117476448 : Int) * 59551261290787759103689 * 81308064351684358326986360915238617019996326766075148022500491310631065 := rfl
  have hBridge23 : ((q11EdgeS003G020082P03LogY ^ 2) * q11EdgeS003G020082P03LogH2) = N3.frac (15651984860438698371466843806383582181291067338958478254795299518781834607585813506117476448) (4841997785255340842232722440122726304111158644731994094226669275771388094445398710641359498785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4841997785255340842232722440122726304111158644731994094226669275771388094445398710641359498785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14525993355766022526698167320368178912333475934195982282680007827314164283336196131924078496355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4841997785255340842232722440122726304111158644731994094226669275771388094445398710641359498785 + (15651984860438698371466843806383582181291067338958478254795299518781834607585813506117476448 : Int) * 3) * (14525993355766022526698167320368178912333475934195982282680007827314164283336196131924078496355 : Int) = (4888953739836656937347122971541877050655031846748869528991055174327733598268156151159711928129 : Int) * 3 * 4841997785255340842232722440122726304111158644731994094226669275771388094445398710641359498785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082P03LogY ^ 2) * q11EdgeS003G020082P03LogH2)) = N3.frac (4888953739836656937347122971541877050655031846748869528991055174327733598268156151159711928129) (14525993355766022526698167320368178912333475934195982282680007827314164283336196131924078496355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14525993355766022526698167320368178912333475934195982282680007827314164283336196131924078496355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14525993355766022526698167320368178912333475934195982282680007827314164283336196131924078496355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4888953739836656937347122971541877050655031846748869528991055174327733598268156151159711928129 : Int) * 14525993355766022526698167320368178912333475934195982282680007827314164283336196131924078496355 = (4888953739836656937347122971541877050655031846748869528991055174327733598268156151159711928129 : Int) * 14525993355766022526698167320368178912333475934195982282680007827314164283336196131924078496355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082P03LogY ^ 2) * q11EdgeS003G020082P03LogH2)) = q11EdgeS003G020082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P03LogY ^ 2) 1 4 q11EdgeS003G020082P03LogH2 q11EdgeS003G020082P03LogH1 q11EdgeS003G020082P03LogH2_exact hBridge32
theorem q11EdgeS003G020082P03LogH0_exact : hsum (q11EdgeS003G020082P03LogY ^ 2) 0 6 = q11EdgeS003G020082P03LogH0 := by
  have hBridge1 : q11EdgeS003G020082P03LogY = N3.frac (-30846635811) (244031271133) := rfl
  have hInt2 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30846635811 : Int) * (-30846635811 : Int) * (59551261290787759103689 : Int) = (951514940856467627721 : Int) * 244031271133 * 244031271133 := rfl
  have hBridge6 : (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) = N3.frac (951514940856467627721) (59551261290787759103689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P03LogY ^ 2) = (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) := pow_two q11EdgeS003G020082P03LogY
  have hBridge8 : (q11EdgeS003G020082P03LogY ^ 2) = N3.frac (951514940856467627721) (59551261290787759103689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P03LogH0 = N3.frac (289897712788693333981565072773207063786217783908076034651114109522723525994887041304973895680317880192856761711205868) (288347075279156439699186391421672297590257005501562932297826622177166641116594639704984375960814046157745297884517865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P03LogH1 = N3.frac (4888953739836656937347122971541877050655031846748869528991055174327733598268156151159711928129) (14525993355766022526698167320368178912333475934195982282680007827314164283336196131924078496355) := rfl
  have hInt19 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14525993355766022526698167320368178912333475934195982282680007827314164283336196131924078496355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (288347075279156439699186391421672297590257005501562932297826622177166641116594639704984375960814046157745297884517865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (951514940856467627721 : Int) * (4888953739836656937347122971541877050655031846748869528991055174327733598268156151159711928129 : Int) * (288347075279156439699186391421672297590257005501562932297826622177166641116594639704984375960814046157745297884517865 : Int) = (1550637509536894282378681351534766195960778406513102353287487345556884878292401599989519719503834035111463826688003 : Int) * 59551261290787759103689 * 14525993355766022526698167320368178912333475934195982282680007827314164283336196131924078496355 := rfl
  have hBridge23 : ((q11EdgeS003G020082P03LogY ^ 2) * q11EdgeS003G020082P03LogH1) = N3.frac (1550637509536894282378681351534766195960778406513102353287487345556884878292401599989519719503834035111463826688003) (288347075279156439699186391421672297590257005501562932297826622177166641116594639704984375960814046157745297884517865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (288347075279156439699186391421672297590257005501562932297826622177166641116594639704984375960814046157745297884517865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (288347075279156439699186391421672297590257005501562932297826622177166641116594639704984375960814046157745297884517865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 288347075279156439699186391421672297590257005501562932297826622177166641116594639704984375960814046157745297884517865 + (1550637509536894282378681351534766195960778406513102353287487345556884878292401599989519719503834035111463826688003 : Int) * 1) * (288347075279156439699186391421672297590257005501562932297826622177166641116594639704984375960814046157745297884517865 : Int) = (289897712788693333981565072773207063786217783908076034651114109522723525994887041304973895680317880192856761711205868 : Int) * 1 * 288347075279156439699186391421672297590257005501562932297826622177166641116594639704984375960814046157745297884517865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082P03LogY ^ 2) * q11EdgeS003G020082P03LogH1)) = N3.frac (289897712788693333981565072773207063786217783908076034651114109522723525994887041304973895680317880192856761711205868) (288347075279156439699186391421672297590257005501562932297826622177166641116594639704984375960814046157745297884517865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (288347075279156439699186391421672297590257005501562932297826622177166641116594639704984375960814046157745297884517865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (288347075279156439699186391421672297590257005501562932297826622177166641116594639704984375960814046157745297884517865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (289897712788693333981565072773207063786217783908076034651114109522723525994887041304973895680317880192856761711205868 : Int) * 288347075279156439699186391421672297590257005501562932297826622177166641116594639704984375960814046157745297884517865 = (289897712788693333981565072773207063786217783908076034651114109522723525994887041304973895680317880192856761711205868 : Int) * 288347075279156439699186391421672297590257005501562932297826622177166641116594639704984375960814046157745297884517865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082P03LogY ^ 2) * q11EdgeS003G020082P03LogH1)) = q11EdgeS003G020082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P03LogY ^ 2) 0 5 q11EdgeS003G020082P03LogH1 q11EdgeS003G020082P03LogH0 q11EdgeS003G020082P03LogH1_exact hBridge32
theorem q11EdgeS003G020082P03LogP0_exact : (q11EdgeS003G020082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G020082P03LogP0 := by
  have hBridge1 : q11EdgeS003G020082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G020082P03LogP1_exact : (q11EdgeS003G020082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G020082P03LogP1 := by
  have hBridge1 : q11EdgeS003G020082P03LogP1 = N3.frac (951514940856467627721) (59551261290787759103689) := rfl
  have hBridge2 : q11EdgeS003G020082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082P03LogY = N3.frac (-30846635811) (244031271133) := rfl
  have hInt4 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30846635811 : Int) * (-30846635811 : Int) * (59551261290787759103689 : Int) = (951514940856467627721 : Int) * 244031271133 * 244031271133 := rfl
  have hBridge8 : (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) = N3.frac (951514940856467627721) (59551261290787759103689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P03LogY ^ 2) = (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) := pow_two q11EdgeS003G020082P03LogY
  have hBridge10 : (q11EdgeS003G020082P03LogY ^ 2) = N3.frac (951514940856467627721) (59551261290787759103689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (951514940856467627721 : Int) * (59551261290787759103689 : Int) = (951514940856467627721 : Int) * 1 * 59551261290787759103689 := rfl
  have hBridge15 : (q11EdgeS003G020082P03LogP0 * (q11EdgeS003G020082P03LogY ^ 2)) = N3.frac (951514940856467627721) (59551261290787759103689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (951514940856467627721 : Int) * 59551261290787759103689 = (951514940856467627721 : Int) * 59551261290787759103689 := rfl
  have hBridge19 : (q11EdgeS003G020082P03LogP0 * (q11EdgeS003G020082P03LogY ^ 2)) = q11EdgeS003G020082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P03LogY ^ 2) 0 q11EdgeS003G020082P03LogP0 q11EdgeS003G020082P03LogP1 q11EdgeS003G020082P03LogP0_exact hBridge19
theorem q11EdgeS003G020082P03LogP2_exact : (q11EdgeS003G020082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G020082P03LogP2 := by
  have hBridge1 : q11EdgeS003G020082P03LogP2 = N3.frac (905380682673087087539316100814037447653841) (3546352721323676560535340248203064896653408721) := rfl
  have hBridge2 : q11EdgeS003G020082P03LogP1 = N3.frac (951514940856467627721) (59551261290787759103689) := rfl
  have hBridge3 : q11EdgeS003G020082P03LogY = N3.frac (-30846635811) (244031271133) := rfl
  have hInt4 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30846635811 : Int) * (-30846635811 : Int) * (59551261290787759103689 : Int) = (951514940856467627721 : Int) * 244031271133 * 244031271133 := rfl
  have hBridge8 : (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) = N3.frac (951514940856467627721) (59551261290787759103689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P03LogY ^ 2) = (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) := pow_two q11EdgeS003G020082P03LogY
  have hBridge10 : (q11EdgeS003G020082P03LogY ^ 2) = N3.frac (951514940856467627721) (59551261290787759103689) := hBridge9.trans hBridge8
  have hInt11 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3546352721323676560535340248203064896653408721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (951514940856467627721 : Int) * (951514940856467627721 : Int) * (3546352721323676560535340248203064896653408721 : Int) = (905380682673087087539316100814037447653841 : Int) * 59551261290787759103689 * 59551261290787759103689 := rfl
  have hBridge15 : (q11EdgeS003G020082P03LogP1 * (q11EdgeS003G020082P03LogY ^ 2)) = N3.frac (905380682673087087539316100814037447653841) (3546352721323676560535340248203064896653408721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3546352721323676560535340248203064896653408721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3546352721323676560535340248203064896653408721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (905380682673087087539316100814037447653841 : Int) * 3546352721323676560535340248203064896653408721 = (905380682673087087539316100814037447653841 : Int) * 3546352721323676560535340248203064896653408721 := rfl
  have hBridge19 : (q11EdgeS003G020082P03LogP1 * (q11EdgeS003G020082P03LogY ^ 2)) = q11EdgeS003G020082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P03LogY ^ 2) 1 q11EdgeS003G020082P03LogP1 q11EdgeS003G020082P03LogP2 q11EdgeS003G020082P03LogP1_exact hBridge19
theorem q11EdgeS003G020082P03LogP3_exact : (q11EdgeS003G020082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G020082P03LogP3 := by
  have hBridge1 : q11EdgeS003G020082P03LogP3 = N3.frac (861483246726270745188185494143537913345035989652682918463726361) (211189777536842489161003534844775628623367082509286098759741535871769) := rfl
  have hBridge2 : q11EdgeS003G020082P03LogP2 = N3.frac (905380682673087087539316100814037447653841) (3546352721323676560535340248203064896653408721) := rfl
  have hBridge3 : q11EdgeS003G020082P03LogY = N3.frac (-30846635811) (244031271133) := rfl
  have hInt4 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30846635811 : Int) * (-30846635811 : Int) * (59551261290787759103689 : Int) = (951514940856467627721 : Int) * 244031271133 * 244031271133 := rfl
  have hBridge8 : (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) = N3.frac (951514940856467627721) (59551261290787759103689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P03LogY ^ 2) = (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) := pow_two q11EdgeS003G020082P03LogY
  have hBridge10 : (q11EdgeS003G020082P03LogY ^ 2) = N3.frac (951514940856467627721) (59551261290787759103689) := hBridge9.trans hBridge8
  have hInt11 : (3546352721323676560535340248203064896653408721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (211189777536842489161003534844775628623367082509286098759741535871769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (905380682673087087539316100814037447653841 : Int) * (951514940856467627721 : Int) * (211189777536842489161003534844775628623367082509286098759741535871769 : Int) = (861483246726270745188185494143537913345035989652682918463726361 : Int) * 3546352721323676560535340248203064896653408721 * 59551261290787759103689 := rfl
  have hBridge15 : (q11EdgeS003G020082P03LogP2 * (q11EdgeS003G020082P03LogY ^ 2)) = N3.frac (861483246726270745188185494143537913345035989652682918463726361) (211189777536842489161003534844775628623367082509286098759741535871769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (211189777536842489161003534844775628623367082509286098759741535871769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (211189777536842489161003534844775628623367082509286098759741535871769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (861483246726270745188185494143537913345035989652682918463726361 : Int) * 211189777536842489161003534844775628623367082509286098759741535871769 = (861483246726270745188185494143537913345035989652682918463726361 : Int) * 211189777536842489161003534844775628623367082509286098759741535871769 := rfl
  have hBridge19 : (q11EdgeS003G020082P03LogP2 * (q11EdgeS003G020082P03LogY ^ 2)) = q11EdgeS003G020082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P03LogY ^ 2) 2 q11EdgeS003G020082P03LogP2 q11EdgeS003G020082P03LogP3 q11EdgeS003G020082P03LogP2_exact hBridge19
theorem q11EdgeS003G020082P03LogP4_exact : (q11EdgeS003G020082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G020082P03LogP4 := by
  have hBridge1 : q11EdgeS003G020082P03LogP4 = N3.frac (819714180557585217176525653749346934889847174296858649810238322462979926195362053281) (12576617624039846343461616727591496893795217259044140504484855261743865180377658988678855841) := rfl
  have hBridge2 : q11EdgeS003G020082P03LogP3 = N3.frac (861483246726270745188185494143537913345035989652682918463726361) (211189777536842489161003534844775628623367082509286098759741535871769) := rfl
  have hBridge3 : q11EdgeS003G020082P03LogY = N3.frac (-30846635811) (244031271133) := rfl
  have hInt4 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30846635811 : Int) * (-30846635811 : Int) * (59551261290787759103689 : Int) = (951514940856467627721 : Int) * 244031271133 * 244031271133 := rfl
  have hBridge8 : (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) = N3.frac (951514940856467627721) (59551261290787759103689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P03LogY ^ 2) = (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) := pow_two q11EdgeS003G020082P03LogY
  have hBridge10 : (q11EdgeS003G020082P03LogY ^ 2) = N3.frac (951514940856467627721) (59551261290787759103689) := hBridge9.trans hBridge8
  have hInt11 : (211189777536842489161003534844775628623367082509286098759741535871769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12576617624039846343461616727591496893795217259044140504484855261743865180377658988678855841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (861483246726270745188185494143537913345035989652682918463726361 : Int) * (951514940856467627721 : Int) * (12576617624039846343461616727591496893795217259044140504484855261743865180377658988678855841 : Int) = (819714180557585217176525653749346934889847174296858649810238322462979926195362053281 : Int) * 211189777536842489161003534844775628623367082509286098759741535871769 * 59551261290787759103689 := rfl
  have hBridge15 : (q11EdgeS003G020082P03LogP3 * (q11EdgeS003G020082P03LogY ^ 2)) = N3.frac (819714180557585217176525653749346934889847174296858649810238322462979926195362053281) (12576617624039846343461616727591496893795217259044140504484855261743865180377658988678855841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12576617624039846343461616727591496893795217259044140504484855261743865180377658988678855841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12576617624039846343461616727591496893795217259044140504484855261743865180377658988678855841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (819714180557585217176525653749346934889847174296858649810238322462979926195362053281 : Int) * 12576617624039846343461616727591496893795217259044140504484855261743865180377658988678855841 = (819714180557585217176525653749346934889847174296858649810238322462979926195362053281 : Int) * 12576617624039846343461616727591496893795217259044140504484855261743865180377658988678855841 := rfl
  have hBridge19 : (q11EdgeS003G020082P03LogP3 * (q11EdgeS003G020082P03LogY ^ 2)) = q11EdgeS003G020082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P03LogY ^ 2) 3 q11EdgeS003G020082P03LogP3 q11EdgeS003G020082P03LogP4 q11EdgeS003G020082P03LogP3_exact hBridge19
theorem q11EdgeS003G020082P03LogP5_exact : (q11EdgeS003G020082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G020082P03LogP5 := by
  have hBridge1 : q11EdgeS003G020082P03LogP5 = N3.frac (779970290032458524098027248823248132146498659138355056180935662809496899552495395638932921106281674602601) (748953442283523219997886730965382591143524689614449174799549667992640626276869194038920457041075444565572202297449) := rfl
  have hBridge2 : q11EdgeS003G020082P03LogP4 = N3.frac (819714180557585217176525653749346934889847174296858649810238322462979926195362053281) (12576617624039846343461616727591496893795217259044140504484855261743865180377658988678855841) := rfl
  have hBridge3 : q11EdgeS003G020082P03LogY = N3.frac (-30846635811) (244031271133) := rfl
  have hInt4 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30846635811 : Int) * (-30846635811 : Int) * (59551261290787759103689 : Int) = (951514940856467627721 : Int) * 244031271133 * 244031271133 := rfl
  have hBridge8 : (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) = N3.frac (951514940856467627721) (59551261290787759103689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P03LogY ^ 2) = (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) := pow_two q11EdgeS003G020082P03LogY
  have hBridge10 : (q11EdgeS003G020082P03LogY ^ 2) = N3.frac (951514940856467627721) (59551261290787759103689) := hBridge9.trans hBridge8
  have hInt11 : (12576617624039846343461616727591496893795217259044140504484855261743865180377658988678855841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (748953442283523219997886730965382591143524689614449174799549667992640626276869194038920457041075444565572202297449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (819714180557585217176525653749346934889847174296858649810238322462979926195362053281 : Int) * (951514940856467627721 : Int) * (748953442283523219997886730965382591143524689614449174799549667992640626276869194038920457041075444565572202297449 : Int) = (779970290032458524098027248823248132146498659138355056180935662809496899552495395638932921106281674602601 : Int) * 12576617624039846343461616727591496893795217259044140504484855261743865180377658988678855841 * 59551261290787759103689 := rfl
  have hBridge15 : (q11EdgeS003G020082P03LogP4 * (q11EdgeS003G020082P03LogY ^ 2)) = N3.frac (779970290032458524098027248823248132146498659138355056180935662809496899552495395638932921106281674602601) (748953442283523219997886730965382591143524689614449174799549667992640626276869194038920457041075444565572202297449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (748953442283523219997886730965382591143524689614449174799549667992640626276869194038920457041075444565572202297449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (748953442283523219997886730965382591143524689614449174799549667992640626276869194038920457041075444565572202297449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (779970290032458524098027248823248132146498659138355056180935662809496899552495395638932921106281674602601 : Int) * 748953442283523219997886730965382591143524689614449174799549667992640626276869194038920457041075444565572202297449 = (779970290032458524098027248823248132146498659138355056180935662809496899552495395638932921106281674602601 : Int) * 748953442283523219997886730965382591143524689614449174799549667992640626276869194038920457041075444565572202297449 := rfl
  have hBridge19 : (q11EdgeS003G020082P03LogP4 * (q11EdgeS003G020082P03LogY ^ 2)) = q11EdgeS003G020082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P03LogY ^ 2) 4 q11EdgeS003G020082P03LogP4 q11EdgeS003G020082P03LogP5 q11EdgeS003G020082P03LogP4_exact hBridge19
theorem q11EdgeS003G020082P03LogP6_exact : (q11EdgeS003G020082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G020082P03LogP6 := by
  have hBridge1 : q11EdgeS003G020082P03LogP6 = N3.frac (742153384390036674606583036005980326120151259433368389209233979231530319080455258740885878099120549240339331117044933886302321) (44601122136061020428274365408741987041664714754482399526959786061886030665181797368967616664228499862947144578643726063518462210811189361) := rfl
  have hBridge2 : q11EdgeS003G020082P03LogP5 = N3.frac (779970290032458524098027248823248132146498659138355056180935662809496899552495395638932921106281674602601) (748953442283523219997886730965382591143524689614449174799549667992640626276869194038920457041075444565572202297449) := rfl
  have hBridge3 : q11EdgeS003G020082P03LogY = N3.frac (-30846635811) (244031271133) := rfl
  have hInt4 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30846635811 : Int) * (-30846635811 : Int) * (59551261290787759103689 : Int) = (951514940856467627721 : Int) * 244031271133 * 244031271133 := rfl
  have hBridge8 : (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) = N3.frac (951514940856467627721) (59551261290787759103689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P03LogY ^ 2) = (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) := pow_two q11EdgeS003G020082P03LogY
  have hBridge10 : (q11EdgeS003G020082P03LogY ^ 2) = N3.frac (951514940856467627721) (59551261290787759103689) := hBridge9.trans hBridge8
  have hInt11 : (748953442283523219997886730965382591143524689614449174799549667992640626276869194038920457041075444565572202297449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44601122136061020428274365408741987041664714754482399526959786061886030665181797368967616664228499862947144578643726063518462210811189361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (779970290032458524098027248823248132146498659138355056180935662809496899552495395638932921106281674602601 : Int) * (951514940856467627721 : Int) * (44601122136061020428274365408741987041664714754482399526959786061886030665181797368967616664228499862947144578643726063518462210811189361 : Int) = (742153384390036674606583036005980326120151259433368389209233979231530319080455258740885878099120549240339331117044933886302321 : Int) * 748953442283523219997886730965382591143524689614449174799549667992640626276869194038920457041075444565572202297449 * 59551261290787759103689 := rfl
  have hBridge15 : (q11EdgeS003G020082P03LogP5 * (q11EdgeS003G020082P03LogY ^ 2)) = N3.frac (742153384390036674606583036005980326120151259433368389209233979231530319080455258740885878099120549240339331117044933886302321) (44601122136061020428274365408741987041664714754482399526959786061886030665181797368967616664228499862947144578643726063518462210811189361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44601122136061020428274365408741987041664714754482399526959786061886030665181797368967616664228499862947144578643726063518462210811189361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44601122136061020428274365408741987041664714754482399526959786061886030665181797368967616664228499862947144578643726063518462210811189361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (742153384390036674606583036005980326120151259433368389209233979231530319080455258740885878099120549240339331117044933886302321 : Int) * 44601122136061020428274365408741987041664714754482399526959786061886030665181797368967616664228499862947144578643726063518462210811189361 = (742153384390036674606583036005980326120151259433368389209233979231530319080455258740885878099120549240339331117044933886302321 : Int) * 44601122136061020428274365408741987041664714754482399526959786061886030665181797368967616664228499862947144578643726063518462210811189361 := rfl
  have hBridge19 : (q11EdgeS003G020082P03LogP5 * (q11EdgeS003G020082P03LogY ^ 2)) = q11EdgeS003G020082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P03LogY ^ 2) 5 q11EdgeS003G020082P03LogP5 q11EdgeS003G020082P03LogP6 q11EdgeS003G020082P03LogP5_exact hBridge19
def q11EdgeS003G020082P03LogPositive : QI := ⟨((1244785656587 : Rat) / 1099511627776), ((1244785656599 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G020082P03LogPositive_exact : logPos q11EdgeS003G020082P03LogArgument q11EdgeS003G020082P03LogK = q11EdgeS003G020082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G020082P03LogArgument q11EdgeS003G020082P03LogK q11EdgeS003G020082P03LogDown q11EdgeS003G020082P03LogUp q11EdgeS003G020082P03LogY q11EdgeS003G020082P03LogH0 q11EdgeS003G020082P03LogP6 q11EdgeS003G020082P03LogPositive
    q11EdgeS003G020082P03LogDown_exact q11EdgeS003G020082P03LogUp_exact q11EdgeS003G020082P03LogY_exact q11EdgeS003G020082P03LogH0_exact q11EdgeS003G020082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P03LogDown = N3.frac (106592317661) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G020082P03LogUp = N3.frac (852738541289) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G020082P03LogY = N3.frac (-30846635811) (244031271133) := rfl
  have hBridge7 : q11EdgeS003G020082P03LogH0 = N3.frac (289897712788693333981565072773207063786217783908076034651114109522723525994887041304973895680317880192856761711205868) (288347075279156439699186391421672297590257005501562932297826622177166641116594639704984375960814046157745297884517865) := rfl
  have hBridge8 : q11EdgeS003G020082P03LogP6 = N3.frac (742153384390036674606583036005980326120151259433368389209233979231530319080455258740885878099120549240339331117044933886302321) (44601122136061020428274365408741987041664714754482399526959786061886030665181797368967616664228499862947144578643726063518462210811189361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (106592317661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106592317660 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G020082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (244031271133 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 244031271132 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-30846635811 : Int) * 1 < (0 : Int) * 244031271133 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30846635810 rfl
  have hBridge16 : q11EdgeS003G020082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G020082P03LogY) = N3.frac (30846635811) (244031271133) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-30846635811) (244031271133))
  have hInt18 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (288347075279156439699186391421672297590257005501562932297826622177166641116594639704984375960814046157745297884517865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70365703307855386799755119244525977785523069848704576586833451143141703360046612387501489381622219881315519676012630436797291045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-30846635811 : Int) * (289897712788693333981565072773207063786217783908076034651114109522723525994887041304973895680317880192856761711205868 : Int) * (70365703307855386799755119244525977785523069848704576586833451143141703360046612387501489381622219881315519676012630436797291045 : Int) = (-8942369168834700471892728387632830095106106741343917742579933381851019635206072011217843942912671731020582972194376567842138948 : Int) * 244031271133 * 288347075279156439699186391421672297590257005501562932297826622177166641116594639704984375960814046157745297884517865 := rfl
  have hBridge22 : (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogH0) = N3.frac (-8942369168834700471892728387632830095106106741343917742579933381851019635206072011217843942912671731020582972194376567842138948) (70365703307855386799755119244525977785523069848704576586833451143141703360046612387501489381622219881315519676012630436797291045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (70365703307855386799755119244525977785523069848704576586833451143141703360046612387501489381622219881315519676012630436797291045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70365703307855386799755119244525977785523069848704576586833451143141703360046612387501489381622219881315519676012630436797291045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8942369168834700471892728387632830095106106741343917742579933381851019635206072011217843942912671731020582972194376567842138948 : Int) * (70365703307855386799755119244525977785523069848704576586833451143141703360046612387501489381622219881315519676012630436797291045 : Int) = (-17884738337669400943785456775265660190212213482687835485159866763702039270412144022435687885825343462041165944388753135684277896 : Int) * 1 * 70365703307855386799755119244525977785523069848704576586833451143141703360046612387501489381622219881315519676012630436797291045 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogH0)) = N3.frac (-17884738337669400943785456775265660190212213482687835485159866763702039270412144022435687885825343462041165944388753135684277896) (70365703307855386799755119244525977785523069848704576586833451143141703360046612387501489381622219881315519676012630436797291045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (44601122136061020428274365408741987041664714754482399526959786061886030665181797368967616664228499862947144578643726063518462210811189361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10884068528821154992764873444374232208205654573930199966039954495655784266600131536482802502485154072320707979119158156415852631717679954824396016013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30846635811 : Int) * (742153384390036674606583036005980326120151259433368389209233979231530319080455258740885878099120549240339331117044933886302321 : Int) * (10884068528821154992764873444374232208205654573930199966039954495655784266600131536482802502485154072320707979119158156415852631717679954824396016013 : Int) = (22892935164180553678522778614807175137859316527974092922936942835641353400879427774459881097236512541803040057026824890113340577331017331 : Int) * 244031271133 * 44601122136061020428274365408741987041664714754482399526959786061886030665181797368967616664228499862947144578643726063518462210811189361 := rfl
  have hBridge32 : ((-q11EdgeS003G020082P03LogY) * q11EdgeS003G020082P03LogP6) = N3.frac (22892935164180553678522778614807175137859316527974092922936942835641353400879427774459881097236512541803040057026824890113340577331017331) (10884068528821154992764873444374232208205654573930199966039954495655784266600131536482802502485154072320707979119158156415852631717679954824396016013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (244031271133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-30846635811 : Int) * (-30846635811 : Int) * (59551261290787759103689 : Int) = (951514940856467627721 : Int) * 244031271133 * 244031271133 := rfl
  have hBridge37 : (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) = N3.frac (951514940856467627721) (59551261290787759103689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G020082P03LogY ^ 2) = (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogY) := pow_two q11EdgeS003G020082P03LogY
  have hBridge39 : (q11EdgeS003G020082P03LogY ^ 2) = N3.frac (951514940856467627721) (59551261290787759103689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 59551261290787759103689 - (951514940856467627721 : Int) * 1) * (59551261290787759103689 : Int) = (58599746349931291475968 : Int) * 1 * 59551261290787759103689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G020082P03LogY ^ 2)) = N3.frac (58599746349931291475968) (59551261290787759103689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (10884068528821154992764873444374232208205654573930199966039954495655784266600131536482802502485154072320707979119158156415852631717679954824396016013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (59551261290787759103689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (10710161988506095858000082769103673491000153393190379621003113905659055917644218598667688338167308056076372920049126668626433971251491466028888621056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (58599746349931291475968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (22892935164180553678522778614807175137859316527974092922936942835641353400879427774459881097236512541803040057026824890113340577331017331 : Int) * 59551261290787759103689 * (10710161988506095858000082769103673491000153393190379621003113905659055917644218598667688338167308056076372920049126668626433971251491466028888621056 : Int) = (22892935164180553678522778614807175137859316527974092922936942835641353400879427774459881097236512541803040057026824890113340577331017331 : Int) * 10884068528821154992764873444374232208205654573930199966039954495655784266600131536482802502485154072320707979119158156415852631717679954824396016013 * (58599746349931291475968 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G020082P03LogY) * q11EdgeS003G020082P03LogP6) / ((1 : Rat) - (q11EdgeS003G020082P03LogY ^ 2))) = N3.frac (22892935164180553678522778614807175137859316527974092922936942835641353400879427774459881097236512541803040057026824890113340577331017331) (10710161988506095858000082769103673491000153393190379621003113905659055917644218598667688338167308056076372920049126668626433971251491466028888621056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10710161988506095858000082769103673491000153393190379621003113905659055917644218598667688338167308056076372920049126668626433971251491466028888621056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5355080994253047929000041384551836745500076696595189810501556952829527958822109299333844169083654028038186460024563334313216985625745733014444310528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (22892935164180553678522778614807175137859316527974092922936942835641353400879427774459881097236512541803040057026824890113340577331017331 : Int) * (5355080994253047929000041384551836745500076696595189810501556952829527958822109299333844169083654028038186460024563334313216985625745733014444310528 : Int) = (22892935164180553678522778614807175137859316527974092922936942835641353400879427774459881097236512541803040057026824890113340577331017331 : Int) * 1 * 10710161988506095858000082769103673491000153393190379621003113905659055917644218598667688338167308056076372920049126668626433971251491466028888621056 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G020082P03LogY) * q11EdgeS003G020082P03LogP6) / ((1 : Rat) - (q11EdgeS003G020082P03LogY ^ 2)))) = N3.frac (22892935164180553678522778614807175137859316527974092922936942835641353400879427774459881097236512541803040057026824890113340577331017331) (5355080994253047929000041384551836745500076696595189810501556952829527958822109299333844169083654028038186460024563334313216985625745733014444310528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G020082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G020082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G020082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G020082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((852738541289 : Int) * 137438953472 - (106592317661 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS003G020082P03LogUp - q11EdgeS003G020082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (852738541288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (106592317661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (852738541288 : Int) = (1 : Int) * 1099511627776 * (106592317661 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G020082P03LogUp - q11EdgeS003G020082P03LogDown) / q11EdgeS003G020082P03LogDown) = N3.frac (1) (852738541288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (70365703307855386799755119244525977785523069848704576586833451143141703360046612387501489381622219881315519676012630436797291045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5355080994253047929000041384551836745500076696595189810501556952829527958822109299333844169083654028038186460024563334313216985625745733014444310528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2061706182787423452665015933052457147017529528189148077043099426839368264146512080243530005097206800794701787109456883710588539465912107210561059553280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17884738337669400943785456775265660190212213482687835485159866763702039270412144022435687885825343462041165944388753135684277896 : Int) * 5355080994253047929000041384551836745500076696595189810501556952829527958822109299333844169083654028038186460024563334313216985625745733014444310528 - (22892935164180553678522778614807175137859316527974092922936942835641353400879427774459881097236512541803040057026824890113340577331017331 : Int) * 70365703307855386799755119244525977785523069848704576586833451143141703360046612387501489381622219881315519676012630436797291045) * (2061706182787423452665015933052457147017529528189148077043099426839368264146512080243530005097206800794701787109456883710588539465912107210561059553280 : Int) = (-524020565069973135782408806208151027003617274888672703913091130771505082561219401081289329069678414056918805186605585428856569466762636639981500474099 : Int) * 70365703307855386799755119244525977785523069848704576586833451143141703360046612387501489381622219881315519676012630436797291045 * 5355080994253047929000041384551836745500076696595189810501556952829527958822109299333844169083654028038186460024563334313216985625745733014444310528 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082P03LogY) * q11EdgeS003G020082P03LogP6) / ((1 : Rat) - (q11EdgeS003G020082P03LogY ^ 2))))) = N3.frac (-524020565069973135782408806208151027003617274888672703913091130771505082561219401081289329069678414056918805186605585428856569466762636639981500474099) (2061706182787423452665015933052457147017529528189148077043099426839368264146512080243530005097206800794701787109456883710588539465912107210561059553280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G020082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2061706182787423452665015933052457147017529528189148077043099426839368264146512080243530005097206800794701787109456883710588539465912107210561059553280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (196619623450033517138005822472806658460381462878145988182363455470978571333552558922150612363548927382917574606843651171740392634001932831817728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-524020565069973135782408806208151027003617274888672703913091130771505082561219401081289329069678414056918805186605585428856569466762636639981500474099 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2061706182787423452665015933052457147017529528189148077043099426839368264146512080243530005097206800794701787109456883710588539465912107210561059553280) * (196619623450033517138005822472806658460381462878145988182363455470978571333552558922150612363548927382917574606843651171740392634001932831817728000000000000000000000 : Int) = (222598179856705330703212863976482152921396339429009585310575119874782704734860548351368096530335818144929685462189401862793310992027368875747983018162285044123217277 : Int) * 2061706182787423452665015933052457147017529528189148077043099426839368264146512080243530005097206800794701787109456883710588539465912107210561059553280 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082P03LogY) * q11EdgeS003G020082P03LogP6) / ((1 : Rat) - (q11EdgeS003G020082P03LogY ^ 2))))) + ((q11EdgeS003G020082P03LogK : Rat) * L2.lo)) = N3.frac (222598179856705330703212863976482152921396339429009585310575119874782704734860548351368096530335818144929685462189401862793310992027368875747983018162285044123217277) (196619623450033517138005822472806658460381462878145988182363455470978571333552558922150612363548927382917574606843651171740392634001932831817728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (70365703307855386799755119244525977785523069848704576586833451143141703360046612387501489381622219881315519676012630436797291045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5355080994253047929000041384551836745500076696595189810501556952829527958822109299333844169083654028038186460024563334313216985625745733014444310528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2061706182787423452665015933052457147017529528189148077043099426839368264146512080243530005097206800794701787109456883710588539465912107210561059553280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17884738337669400943785456775265660190212213482687835485159866763702039270412144022435687885825343462041165944388753135684277896 : Int) * 5355080994253047929000041384551836745500076696595189810501556952829527958822109299333844169083654028038186460024563334313216985625745733014444310528 + (22892935164180553678522778614807175137859316527974092922936942835641353400879427774459881097236512541803040057026824890113340577331017331 : Int) * 70365703307855386799755119244525977785523069848704576586833451143141703360046612387501489381622219881315519676012630436797291045) * (2061706182787423452665015933052457147017529528189148077043099426839368264146512080243530005097206800794701787109456883710588539465912107210561059553280 : Int) = (-524020565052345575705989779875688487470215750032521030186551079220843636577775558962612169683344305612046690529417244584945914301375364395436617129229 : Int) * 70365703307855386799755119244525977785523069848704576586833451143141703360046612387501489381622219881315519676012630436797291045 * 5355080994253047929000041384551836745500076696595189810501556952829527958822109299333844169083654028038186460024563334313216985625745733014444310528 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P03LogY) * q11EdgeS003G020082P03LogP6) / ((1 : Rat) - (q11EdgeS003G020082P03LogY ^ 2))))) = N3.frac (-524020565052345575705989779875688487470215750032521030186551079220843636577775558962612169683344305612046690529417244584945914301375364395436617129229) (2061706182787423452665015933052457147017529528189148077043099426839368264146512080243530005097206800794701787109456883710588539465912107210561059553280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2061706182787423452665015933052457147017529528189148077043099426839368264146512080243530005097206800794701787109456883710588539465912107210561059553280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (852738541288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2061706182787423452665015933052457147017529528189148077043099426839368264146512080243530005097206800794701787109456883710588539465912107210561059553280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-524020565052345575705989779875688487470215750032521030186551079220843636577775558962612169683344305612046690529417244584945914301375364395436617129229 : Int) * 852738541288 + (1 : Int) * 2061706182787423452665015933052457147017529528189148077043099426839368264146512080243530005097206800794701787109456883710588539465912107210561059553280) * (2061706182787423452665015933052457147017529528189148077043099426839368264146512080243530005097206800794701787109456883710588539465912107210561059553280 : Int) = (-524020565049927828550251556626069460766505195619631077488521400625595820762906699517611101577425046603683820946879875317220164194103535915279267814669 : Int) * 2061706182787423452665015933052457147017529528189148077043099426839368264146512080243530005097206800794701787109456883710588539465912107210561059553280 * 852738541288 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P03LogY) * q11EdgeS003G020082P03LogP6) / ((1 : Rat) - (q11EdgeS003G020082P03LogY ^ 2))))) + ((q11EdgeS003G020082P03LogUp - q11EdgeS003G020082P03LogDown) / q11EdgeS003G020082P03LogDown)) = N3.frac (-524020565049927828550251556626069460766505195619631077488521400625595820762906699517611101577425046603683820946879875317220164194103535915279267814669) (2061706182787423452665015933052457147017529528189148077043099426839368264146512080243530005097206800794701787109456883710588539465912107210561059553280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G020082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2061706182787423452665015933052457147017529528189148077043099426839368264146512080243530005097206800794701787109456883710588539465912107210561059553280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (196619623450033517138005822472806658460381462878145988182363455470978571333552558922150612363548927382917574606843651171740392634001932831817728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-524020565049927828550251556626069460766505195619631077488521400625595820762906699517611101577425046603683820946879875317220164194103535915279267814669 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2061706182787423452665015933052457147017529528189148077043099426839368264146512080243530005097206800794701787109456883710588539465912107210561059553280) * (196619623450033517138005822472806658460381462878145988182363455470978571333552558922150612363548927382917574606843651171740392634001932831817728000000000000000000000 : Int) = (222598179858617000170784185649651900573683070303561982153398605173157601542759918584651803578804063805112833297913290614130916358436481280773790373886793731564196483 : Int) * 2061706182787423452665015933052457147017529528189148077043099426839368264146512080243530005097206800794701787109456883710588539465912107210561059553280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P03LogY) * q11EdgeS003G020082P03LogP6) / ((1 : Rat) - (q11EdgeS003G020082P03LogY ^ 2))))) + ((q11EdgeS003G020082P03LogUp - q11EdgeS003G020082P03LogDown) / q11EdgeS003G020082P03LogDown)) + ((q11EdgeS003G020082P03LogK : Rat) * L2.hi)) = N3.frac (222598179858617000170784185649651900573683070303561982153398605173157601542759918584651803578804063805112833297913290614130916358436481280773790373886793731564196483) (196619623450033517138005822472806658460381462878145988182363455470978571333552558922150612363548927382917574606843651171740392634001932831817728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (196619623450033517138005822472806658460381462878145988182363455470978571333552558922150612363548927382917574606843651171740392634001932831817728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1244785656587 : Int) * 196619623450033517138005822472806658460381462878145988182363455470978571333552558922150612363548927382917574606843651171740392634001932831817728000000000000000000000 ≤ (222598179856705330703212863976482152921396339429009585310575119874782704734860548351368096530335818144929685462189401862793310992027368875747983018162285044123217277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82218772076472005163167836506045149181618867513951948332462736475065768993433983559861654603718468914119435508423434663331369434761104661845064995618610948396285952 rfl
  have hInt115 : (222598179856705330703212863976482152921396339429009585310575119874782704734860548351368096530335818144929685462189401862793310992027368875747983018162285044123217277 : Int) * 1099511627776 < ((1244785656587 : Int)+1) * 196619623450033517138005822472806658460381462878145988182363455470978571333552558922150612363548927382917574606843651171740392634001932831817728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114400851373561511974837985966761509278762595364194039849900718995912802340118575362288957759830458468798139098420216508409023199240828169972663004381389051603714047 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082P03LogY) * q11EdgeS003G020082P03LogP6) / ((1 : Rat) - (q11EdgeS003G020082P03LogY ^ 2))))) + ((q11EdgeS003G020082P03LogK : Rat) * L2.lo))) = N3.frac (1244785656587) 1099511627776 := root129_rdn_cert (1244785656587 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (196619623450033517138005822472806658460381462878145988182363455470978571333552558922150612363548927382917574606843651171740392634001932831817728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1244785656599 : Int)-1) * 196619623450033517138005822472806658460381462878145988182363455470978571333552558922150612363548927382917574606843651171740392634001932831817728000000000000000000000 < (222598179858617000170784185649651900573683070303561982153398605173157601542759918584651803578804063805112833297913290614130916358436481280773790373886793731564196483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21305722185126454887680896030109818682164683909519622584252563043764424727405425897050231879700894842450479105089845516583142870019492493098875741702865664824311807 rfl
  have hInt119 : (222598179858617000170784185649651900573683070303561982153398605173157601542759918584651803578804063805112833297913290614130916358436481280773790373886793731564196483 : Int) * 1099511627776 ≤ (1244785656599 : Int) * 196619623450033517138005822472806658460381462878145988182363455470978571333552558922150612363548927382917574606843651171740392634001932831817728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175313901264907062250324926442696839778216778968626365598110892427214146606147133025100380483848032540467095501753805655157249763982440338718852258297134335175688192 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P03LogY) * q11EdgeS003G020082P03LogP6) / ((1 : Rat) - (q11EdgeS003G020082P03LogY ^ 2))))) + ((q11EdgeS003G020082P03LogUp - q11EdgeS003G020082P03LogDown) / q11EdgeS003G020082P03LogDown)) + ((q11EdgeS003G020082P03LogK : Rat) * L2.hi))) = N3.frac (1244785656599) 1099511627776 := root129_rup_cert (1244785656599 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G020082P03LogPositive.lo = N3.frac (1244785656587) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G020082P03LogPositive.hi = N3.frac (1244785656599) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1244785656587 : Int) * 1099511627776 = (1244785656587 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082P03LogY) * q11EdgeS003G020082P03LogP6) / ((1 : Rat) - (q11EdgeS003G020082P03LogY ^ 2))))) + ((q11EdgeS003G020082P03LogK : Rat) * L2.lo))) = q11EdgeS003G020082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1244785656599 : Int) * 1099511627776 = (1244785656599 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G020082P03LogY * q11EdgeS003G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P03LogY) * q11EdgeS003G020082P03LogP6) / ((1 : Rat) - (q11EdgeS003G020082P03LogY ^ 2))))) + ((q11EdgeS003G020082P03LogUp - q11EdgeS003G020082P03LogDown) / q11EdgeS003G020082P03LogDown)) + ((q11EdgeS003G020082P03LogK : Rat) * L2.hi))) = q11EdgeS003G020082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G020082P03LogValue : QI := ⟨((1244785656587 : Rat) / 1099511627776), ((1244785656599 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G020082P03LogValue_exact : logI q11EdgeS003G020082P03LogArgument = q11EdgeS003G020082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G020082P03LogArgument q11EdgeS003G020082P03LogK q11EdgeS003G020082P03LogPositive q11EdgeS003G020082P03LogValue q11EdgeS003G020082P03LogK_exact q11EdgeS003G020082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P03LogArgument = N3.frac (314496756807990794246639359576769060899921) (101377158491538238722314598391149001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (101377158491538238722314598391149001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101377158491538238722314598391149001562499 rfl
  have hInt7 : (0 : Int) * 101377158491538238722314598391149001562500 < (314496756807990794246639359576769060899921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314496756807990794246639359576769060899920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G020082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082P03LogPositive.lo = N3.frac (1244785656587) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G020082P03LogPositive.hi = N3.frac (1244785656599) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G020082P03LogValue.lo = N3.frac (1244785656587) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G020082P03LogValue.hi = N3.frac (1244785656599) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1244785656587 : Int) * 1099511627776 = (1244785656587 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G020082P03LogPositive.lo = q11EdgeS003G020082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1244785656599 : Int) * 1099511627776 = (1244785656599 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G020082P03LogPositive.hi = q11EdgeS003G020082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G020082P03AtanMagnitude : Rat := ((552115526113559185911 : Rat) / 98311762431250000000)
def q11EdgeS003G020082P03AtanReduced : Rat := ((98311762431250000000 : Rat) / 552115526113559185911)
def q11EdgeS003G020082P03AtanRatio : Rat := ((-158868476388559185911 : Rat) / 2306773866885486743644)
def q11EdgeS003G020082P03AtanDown : Rat := ((-18930955867 : Rat) / 274877906944)
def q11EdgeS003G020082P03AtanUp : Rat := ((-75723823467 : Rat) / 1099511627776)
def q11EdgeS003G020082P03AtanIndex : Nat := 1
theorem q11EdgeS003G020082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G020082P03AtanArgument = q11EdgeS003G020082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G020082P03AtanArgument = N3.frac (552115526113559185911) (98311762431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (98311762431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98311762431249999999 rfl
  have hInt5 : (0 : Int) * 98311762431250000000 ≤ (552115526113559185911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 552115526113559185911 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G020082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G020082P03AtanMagnitude = N3.frac (552115526113559185911) (98311762431250000000) := rfl
  have hInt8 : (98311762431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98311762431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (552115526113559185911 : Int) * 98311762431250000000 = (552115526113559185911 : Int) * 98311762431250000000 := rfl
  have hBridge11 : q11EdgeS003G020082P03AtanArgument = q11EdgeS003G020082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G020082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G020082P03AtanMagnitude = q11EdgeS003G020082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G020082P03AtanMagnitude = N3.frac (552115526113559185911) (98311762431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (98311762431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98311762431249999999 rfl
  have hInt5 : (1 : Int) * 98311762431250000000 < (552115526113559185911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 453803763682309185910 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G020082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (98311762431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (552115526113559185911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (552115526113559185911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 98311762431250000000 * (552115526113559185911 : Int) = (98311762431250000000 : Int) * 1 * (552115526113559185911 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G020082P03AtanMagnitude) = N3.frac (98311762431250000000) (552115526113559185911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G020082P03AtanReduced = N3.frac (98311762431250000000) (552115526113559185911) := rfl
  have hInt14 : (552115526113559185911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (552115526113559185911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (98311762431250000000 : Int) * 552115526113559185911 = (98311762431250000000 : Int) * 552115526113559185911 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G020082P03AtanMagnitude) = q11EdgeS003G020082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G020082P03AtanIndex_exact : atIdx q11EdgeS003G020082P03AtanReduced = q11EdgeS003G020082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G020082P03AtanReduced = N3.frac (98311762431250000000) (552115526113559185911) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (552115526113559185911 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 552115526113559185910 rfl
  have hInt12 : (1 : Int) * 552115526113559185911 ≤ (98311762431250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 234378573336440814089 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G020082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (552115526113559185911 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 552115526113559185910 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (98311762431250000000 : Int) * 8 < (3 : Int) * 552115526113559185911 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 869852478890677557732 rfl
  have hBridge25 : q11EdgeS003G020082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G020082P03AtanIndex]
theorem q11EdgeS003G020082P03AtanRatio_exact : (q11EdgeS003G020082P03AtanReduced - (q11EdgeS003G020082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G020082P03AtanReduced * ((q11EdgeS003G020082P03AtanIndex : Rat) / 4)) = q11EdgeS003G020082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G020082P03AtanReduced = N3.frac (98311762431250000000) (552115526113559185911) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G020082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G020082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G020082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G020082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (552115526113559185911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2208462104454236743644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((98311762431250000000 : Int) * 4 - (1 : Int) * 552115526113559185911) * (2208462104454236743644 : Int) = (-158868476388559185911 : Int) * 552115526113559185911 * 4 := rfl
  have hBridge16 : (q11EdgeS003G020082P03AtanReduced - ((q11EdgeS003G020082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-158868476388559185911) (2208462104454236743644) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (552115526113559185911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (552115526113559185911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98311762431250000000 : Int) * (1 : Int) * (552115526113559185911 : Int) = (24577940607812500000 : Int) * 552115526113559185911 * 4 := rfl
  have hBridge22 : (q11EdgeS003G020082P03AtanReduced * ((q11EdgeS003G020082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (24577940607812500000) (552115526113559185911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (552115526113559185911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (552115526113559185911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 552115526113559185911 + (24577940607812500000 : Int) * 1) * (552115526113559185911 : Int) = (576693466721371685911 : Int) * 1 * 552115526113559185911 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G020082P03AtanReduced * ((q11EdgeS003G020082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (576693466721371685911) (552115526113559185911) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2208462104454236743644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (552115526113559185911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2306773866885486743644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (576693466721371685911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-158868476388559185911 : Int) * 552115526113559185911 * (2306773866885486743644 : Int) = (-158868476388559185911 : Int) * 2208462104454236743644 * (576693466721371685911 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082P03AtanReduced - ((q11EdgeS003G020082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082P03AtanReduced * ((q11EdgeS003G020082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-158868476388559185911) (2306773866885486743644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G020082P03AtanRatio = N3.frac (-158868476388559185911) (2306773866885486743644) := rfl
  have hInt35 : (2306773866885486743644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2306773866885486743644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-158868476388559185911 : Int) * 2306773866885486743644 = (-158868476388559185911 : Int) * 2306773866885486743644 := rfl
  have hBridge38 : ((q11EdgeS003G020082P03AtanReduced - ((q11EdgeS003G020082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082P03AtanReduced * ((q11EdgeS003G020082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G020082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G020082P03AtanDown_exact : rdn q11EdgeS003G020082P03AtanRatio = q11EdgeS003G020082P03AtanDown := by
  have hBridge1 : q11EdgeS003G020082P03AtanRatio = N3.frac (-158868476388559185911) (2306773866885486743644) := rfl
  have hInt2 : 0 < (2306773866885486743644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-75723823468 : Int) * 2306773866885486743644 ≤ (-158868476388559185911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354596782631411573456 rfl
  have hInt4 : (-158868476388559185911 : Int) * 1099511627776 < ((-75723823468 : Int)+1) * 2306773866885486743644 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1952177084254075170187 rfl
  have hBridge5 : (rdn q11EdgeS003G020082P03AtanRatio) = N3.frac (-75723823468) 1099511627776 := root129_rdn_cert (-75723823468 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082P03AtanDown = N3.frac (-18930955867) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-75723823468 : Int) * 274877906944 = (-18930955867 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G020082P03AtanRatio) = q11EdgeS003G020082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G020082P03AtanUp_exact : rup q11EdgeS003G020082P03AtanRatio = q11EdgeS003G020082P03AtanUp := by
  have hBridge1 : q11EdgeS003G020082P03AtanRatio = N3.frac (-158868476388559185911) (2306773866885486743644) := rfl
  have hInt2 : 0 < (2306773866885486743644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-75723823467 : Int)-1) * 2306773866885486743644 < (-158868476388559185911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354596782631411573455 rfl
  have hInt4 : (-158868476388559185911 : Int) * 1099511627776 ≤ (-75723823467 : Int) * 2306773866885486743644 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1952177084254075170188 rfl
  have hBridge5 : (rup q11EdgeS003G020082P03AtanRatio) = N3.frac (-75723823467) 1099511627776 := root129_rup_cert (-75723823467 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082P03AtanUp = N3.frac (-75723823467) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-75723823467 : Int) * 1099511627776 = (-75723823467 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G020082P03AtanRatio) = q11EdgeS003G020082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G020082P03AtanH0 : Rat := ((8519544181215604967631742470399662908851829882074333672841125214851662182247590053238005975149254215731451127628794333 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G020082P03AtanH1 : Rat := ((37537654929384471612255401946340216454544523549190719092312783806328609435246137905682701151963 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G020082P03AtanH2 : Rat := ((297922843153974179168312863494820613725336620623300193411818341262363053 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G020082P03AtanH3 : Rat := ((563113132606563511781501672556586864417586730319 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G020082P03AtanH4 : Rat := ((827911071174712842115295 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G020082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082P03AtanP1 : Rat := ((358381090038301721689 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G020082P03AtanP2 : Rat := ((128437005697041325537027943904341613012721 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G020082P03AtanP3 : Rat := ((46029394102961238467781494198347695775497132346284580558605769 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G020082P03AtanP4 : Rat := ((16496064432421825912278380939180250995060739189383257619530935952256028318107823841 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G020082P03AtanP5 : Rat := ((5911877552633392979087003068759937132707456736314870039520675112189165947283343233978235317851420987449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G020082P03AtanP6 : Rat := ((2118705121485722834923958031548288206807905038698463374941103035968150907486745372671127667661384288958544519524445160081361 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G020082P03AtanH6_exact : hsum (-q11EdgeS003G020082P03AtanDown ^ 2) 6 0 = q11EdgeS003G020082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G020082P03AtanDown = N3.frac (-18930955867) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18930955867 : Int) * (-18930955867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358381090038301721689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P03AtanDown ^ 2) = (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) := pow_two q11EdgeS003G020082P03AtanDown
  have hBridge8 : (q11EdgeS003G020082P03AtanDown ^ 2) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P03AtanDown ^ 2)) = N3.frac (-358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G020082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G020082P03AtanH5_exact : hsum (-q11EdgeS003G020082P03AtanDown ^ 2) 5 1 = q11EdgeS003G020082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G020082P03AtanDown = N3.frac (-18930955867) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18930955867 : Int) * (-18930955867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358381090038301721689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P03AtanDown ^ 2) = (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) := pow_two q11EdgeS003G020082P03AtanDown
  have hBridge8 : (q11EdgeS003G020082P03AtanDown ^ 2) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P03AtanDown ^ 2)) = N3.frac (-358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-358381090038301721689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P03AtanDown ^ 2)) * q11EdgeS003G020082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082P03AtanDown ^ 2)) * q11EdgeS003G020082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082P03AtanDown ^ 2)) * q11EdgeS003G020082P03AtanH6)) = q11EdgeS003G020082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P03AtanDown ^ 2) 5 0 q11EdgeS003G020082P03AtanH6 q11EdgeS003G020082P03AtanH5 q11EdgeS003G020082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a3c5d89a3c80c514 : q11EdgeS003G020082P03AtanH4 = N3.frac (827911071174712842115295) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G020082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P03AtanH4_exact : hsum (-q11EdgeS003G020082P03AtanDown ^ 2) 4 2 = q11EdgeS003G020082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G020082P03AtanDown = N3.frac (-18930955867) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18930955867 : Int) * (-18930955867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358381090038301721689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P03AtanDown ^ 2) = (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) := pow_two q11EdgeS003G020082P03AtanDown
  have hBridge8 : (q11EdgeS003G020082P03AtanDown ^ 2) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P03AtanDown ^ 2)) = N3.frac (-358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P03AtanH4 = N3.frac (827911071174712842115295) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a3c5d89a3c80c514
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-358381090038301721689 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-358381090038301721689 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P03AtanDown ^ 2)) * q11EdgeS003G020082P03AtanH5) = N3.frac (-358381090038301721689) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-358381090038301721689 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827911071174712842115295 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082P03AtanDown ^ 2)) * q11EdgeS003G020082P03AtanH5)) = N3.frac (827911071174712842115295) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827911071174712842115295 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827911071174712842115295 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082P03AtanDown ^ 2)) * q11EdgeS003G020082P03AtanH5)) = q11EdgeS003G020082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P03AtanDown ^ 2) 4 1 q11EdgeS003G020082P03AtanH5 q11EdgeS003G020082P03AtanH4 q11EdgeS003G020082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b72affbaae3cbbcf : q11EdgeS003G020082P03AtanH3 = N3.frac (563113132606563511781501672556586864417586730319) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G020082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P03AtanH3_exact : hsum (-q11EdgeS003G020082P03AtanDown ^ 2) 3 3 = q11EdgeS003G020082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G020082P03AtanDown = N3.frac (-18930955867) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18930955867 : Int) * (-18930955867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358381090038301721689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P03AtanDown ^ 2) = (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) := pow_two q11EdgeS003G020082P03AtanDown
  have hBridge8 : (q11EdgeS003G020082P03AtanDown ^ 2) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P03AtanDown ^ 2)) = N3.frac (-358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P03AtanH3 = N3.frac (563113132606563511781501672556586864417586730319) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b72affbaae3cbbcf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P03AtanH4 = N3.frac (827911071174712842115295) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a3c5d89a3c80c514
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-358381090038301721689 : Int) * (827911071174712842115295 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-296707672142371588225653049344744227140133255 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P03AtanDown ^ 2)) * q11EdgeS003G020082P03AtanH4) = N3.frac (-296707672142371588225653049344744227140133255) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-296707672142371588225653049344744227140133255 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563113132606563511781501672556586864417586730319 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082P03AtanDown ^ 2)) * q11EdgeS003G020082P03AtanH4)) = N3.frac (563113132606563511781501672556586864417586730319) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563113132606563511781501672556586864417586730319 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563113132606563511781501672556586864417586730319 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082P03AtanDown ^ 2)) * q11EdgeS003G020082P03AtanH4)) = q11EdgeS003G020082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P03AtanDown ^ 2) 3 2 q11EdgeS003G020082P03AtanH4 q11EdgeS003G020082P03AtanH3 q11EdgeS003G020082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_41769b09a2a11eec : q11EdgeS003G020082P03AtanH2 = N3.frac (297922843153974179168312863494820613725336620623300193411818341262363053) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G020082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P03AtanH2_exact : hsum (-q11EdgeS003G020082P03AtanDown ^ 2) 2 4 = q11EdgeS003G020082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G020082P03AtanDown = N3.frac (-18930955867) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18930955867 : Int) * (-18930955867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358381090038301721689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P03AtanDown ^ 2) = (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) := pow_two q11EdgeS003G020082P03AtanDown
  have hBridge8 : (q11EdgeS003G020082P03AtanDown ^ 2) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P03AtanDown ^ 2)) = N3.frac (-358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P03AtanH2 = N3.frac (297922843153974179168312863494820613725336620623300193411818341262363053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_41769b09a2a11eec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P03AtanH3 = N3.frac (563113132606563511781501672556586864417586730319) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b72affbaae3cbbcf
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-358381090038301721689 : Int) * (563113132606563511781501672556586864417586730319 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-201809098278422974990999958010610236790407346765934851731697836188791 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P03AtanDown ^ 2)) * q11EdgeS003G020082P03AtanH3) = N3.frac (-201809098278422974990999958010610236790407346765934851731697836188791) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-201809098278422974990999958010610236790407346765934851731697836188791 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297922843153974179168312863494820613725336620623300193411818341262363053 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082P03AtanDown ^ 2)) * q11EdgeS003G020082P03AtanH3)) = N3.frac (297922843153974179168312863494820613725336620623300193411818341262363053) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297922843153974179168312863494820613725336620623300193411818341262363053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297922843153974179168312863494820613725336620623300193411818341262363053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082P03AtanDown ^ 2)) * q11EdgeS003G020082P03AtanH3)) = q11EdgeS003G020082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P03AtanDown ^ 2) 2 3 q11EdgeS003G020082P03AtanH3 q11EdgeS003G020082P03AtanH2 q11EdgeS003G020082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0ef323909054e1d6 : q11EdgeS003G020082P03AtanH1 = N3.frac (37537654929384471612255401946340216454544523549190719092312783806328609435246137905682701151963) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G020082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P03AtanH1_exact : hsum (-q11EdgeS003G020082P03AtanDown ^ 2) 1 5 = q11EdgeS003G020082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G020082P03AtanDown = N3.frac (-18930955867) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18930955867 : Int) * (-18930955867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358381090038301721689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P03AtanDown ^ 2) = (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) := pow_two q11EdgeS003G020082P03AtanDown
  have hBridge8 : (q11EdgeS003G020082P03AtanDown ^ 2) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P03AtanDown ^ 2)) = N3.frac (-358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P03AtanH1 = N3.frac (37537654929384471612255401946340216454544523549190719092312783806328609435246137905682701151963) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0ef323909054e1d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P03AtanH2 = N3.frac (297922843153974179168312863494820613725336620623300193411818341262363053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_41769b09a2a11eec
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-358381090038301721689 : Int) * (297922843153974179168312863494820613725336620623300193411818341262363053 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-106769913276831261985474375465091961686612365755782819443091697740356984380324424586482356517 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P03AtanDown ^ 2)) * q11EdgeS003G020082P03AtanH2) = N3.frac (-106769913276831261985474375465091961686612365755782819443091697740356984380324424586482356517) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-106769913276831261985474375465091961686612365755782819443091697740356984380324424586482356517 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37537654929384471612255401946340216454544523549190719092312783806328609435246137905682701151963 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082P03AtanDown ^ 2)) * q11EdgeS003G020082P03AtanH2)) = N3.frac (37537654929384471612255401946340216454544523549190719092312783806328609435246137905682701151963) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37537654929384471612255401946340216454544523549190719092312783806328609435246137905682701151963 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37537654929384471612255401946340216454544523549190719092312783806328609435246137905682701151963 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082P03AtanDown ^ 2)) * q11EdgeS003G020082P03AtanH2)) = q11EdgeS003G020082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P03AtanDown ^ 2) 1 4 q11EdgeS003G020082P03AtanH2 q11EdgeS003G020082P03AtanH1 q11EdgeS003G020082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e08026eb92ad86bc : q11EdgeS003G020082P03AtanH0 = N3.frac (8519544181215604967631742470399662908851829882074333672841125214851662182247590053238005975149254215731451127628794333) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G020082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P03AtanH0_exact : hsum (-q11EdgeS003G020082P03AtanDown ^ 2) 0 6 = q11EdgeS003G020082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G020082P03AtanDown = N3.frac (-18930955867) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18930955867 : Int) * (-18930955867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358381090038301721689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P03AtanDown ^ 2) = (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) := pow_two q11EdgeS003G020082P03AtanDown
  have hBridge8 : (q11EdgeS003G020082P03AtanDown ^ 2) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P03AtanDown ^ 2)) = N3.frac (-358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P03AtanH0 = N3.frac (8519544181215604967631742470399662908851829882074333672841125214851662182247590053238005975149254215731451127628794333) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e08026eb92ad86bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P03AtanH1 = N3.frac (37537654929384471612255401946340216454544523549190719092312783806328609435246137905682701151963) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0ef323909054e1d6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-358381090038301721689 : Int) * (37537654929384471612255401946340216454544523549190719092312783806328609435246137905682701151963 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-13452785691074436777437151287688455810751153685839621186427075505301938892274619796396060674260327730734246522025507 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P03AtanDown ^ 2)) * q11EdgeS003G020082P03AtanH1) = N3.frac (-13452785691074436777437151287688455810751153685839621186427075505301938892274619796396060674260327730734246522025507) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-13452785691074436777437151287688455810751153685839621186427075505301938892274619796396060674260327730734246522025507 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8519544181215604967631742470399662908851829882074333672841125214851662182247590053238005975149254215731451127628794333 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082P03AtanDown ^ 2)) * q11EdgeS003G020082P03AtanH1)) = N3.frac (8519544181215604967631742470399662908851829882074333672841125214851662182247590053238005975149254215731451127628794333) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8519544181215604967631742470399662908851829882074333672841125214851662182247590053238005975149254215731451127628794333 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8519544181215604967631742470399662908851829882074333672841125214851662182247590053238005975149254215731451127628794333 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082P03AtanDown ^ 2)) * q11EdgeS003G020082P03AtanH1)) = q11EdgeS003G020082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P03AtanDown ^ 2) 0 5 q11EdgeS003G020082P03AtanH1 q11EdgeS003G020082P03AtanH0 q11EdgeS003G020082P03AtanH1_exact hBridge33
theorem q11EdgeS003G020082P03AtanP0_exact : (q11EdgeS003G020082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G020082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G020082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3b358578b3f9ea13 : q11EdgeS003G020082P03AtanP1 = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G020082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P03AtanP1_exact : (q11EdgeS003G020082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G020082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G020082P03AtanP1 = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3b358578b3f9ea13
  have hBridge2 : q11EdgeS003G020082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082P03AtanDown = N3.frac (-18930955867) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18930955867 : Int) * (-18930955867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358381090038301721689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P03AtanDown ^ 2) = (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) := pow_two q11EdgeS003G020082P03AtanDown
  have hBridge10 : (q11EdgeS003G020082P03AtanDown ^ 2) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (358381090038301721689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358381090038301721689 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P03AtanP0 * (q11EdgeS003G020082P03AtanDown ^ 2)) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (358381090038301721689 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (358381090038301721689 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P03AtanP0 * (q11EdgeS003G020082P03AtanDown ^ 2)) = q11EdgeS003G020082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P03AtanDown ^ 2) 0 q11EdgeS003G020082P03AtanP0 q11EdgeS003G020082P03AtanP1 q11EdgeS003G020082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_066f783d142e153f : q11EdgeS003G020082P03AtanP2 = N3.frac (128437005697041325537027943904341613012721) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G020082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P03AtanP2_exact : (q11EdgeS003G020082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G020082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G020082P03AtanP2 = N3.frac (128437005697041325537027943904341613012721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_066f783d142e153f
  have hBridge2 : q11EdgeS003G020082P03AtanP1 = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3b358578b3f9ea13
  have hBridge3 : q11EdgeS003G020082P03AtanDown = N3.frac (-18930955867) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18930955867 : Int) * (-18930955867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358381090038301721689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P03AtanDown ^ 2) = (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) := pow_two q11EdgeS003G020082P03AtanDown
  have hBridge10 : (q11EdgeS003G020082P03AtanDown ^ 2) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (358381090038301721689 : Int) * (358381090038301721689 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (128437005697041325537027943904341613012721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P03AtanP1 * (q11EdgeS003G020082P03AtanDown ^ 2)) = N3.frac (128437005697041325537027943904341613012721) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (128437005697041325537027943904341613012721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (128437005697041325537027943904341613012721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P03AtanP1 * (q11EdgeS003G020082P03AtanDown ^ 2)) = q11EdgeS003G020082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P03AtanDown ^ 2) 1 q11EdgeS003G020082P03AtanP1 q11EdgeS003G020082P03AtanP2 q11EdgeS003G020082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8446d8c73c0fe8be : q11EdgeS003G020082P03AtanP3 = N3.frac (46029394102961238467781494198347695775497132346284580558605769) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G020082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P03AtanP3_exact : (q11EdgeS003G020082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G020082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G020082P03AtanP3 = N3.frac (46029394102961238467781494198347695775497132346284580558605769) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8446d8c73c0fe8be
  have hBridge2 : q11EdgeS003G020082P03AtanP2 = N3.frac (128437005697041325537027943904341613012721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_066f783d142e153f
  have hBridge3 : q11EdgeS003G020082P03AtanDown = N3.frac (-18930955867) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18930955867 : Int) * (-18930955867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358381090038301721689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P03AtanDown ^ 2) = (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) := pow_two q11EdgeS003G020082P03AtanDown
  have hBridge10 : (q11EdgeS003G020082P03AtanDown ^ 2) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (128437005697041325537027943904341613012721 : Int) * (358381090038301721689 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (46029394102961238467781494198347695775497132346284580558605769 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P03AtanP2 * (q11EdgeS003G020082P03AtanDown ^ 2)) = N3.frac (46029394102961238467781494198347695775497132346284580558605769) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46029394102961238467781494198347695775497132346284580558605769 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (46029394102961238467781494198347695775497132346284580558605769 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P03AtanP2 * (q11EdgeS003G020082P03AtanDown ^ 2)) = q11EdgeS003G020082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P03AtanDown ^ 2) 2 q11EdgeS003G020082P03AtanP2 q11EdgeS003G020082P03AtanP3 q11EdgeS003G020082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3d4699b1b6778b46 : q11EdgeS003G020082P03AtanP4 = N3.frac (16496064432421825912278380939180250995060739189383257619530935952256028318107823841) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G020082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P03AtanP4_exact : (q11EdgeS003G020082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G020082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G020082P03AtanP4 = N3.frac (16496064432421825912278380939180250995060739189383257619530935952256028318107823841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3d4699b1b6778b46
  have hBridge2 : q11EdgeS003G020082P03AtanP3 = N3.frac (46029394102961238467781494198347695775497132346284580558605769) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8446d8c73c0fe8be
  have hBridge3 : q11EdgeS003G020082P03AtanDown = N3.frac (-18930955867) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18930955867 : Int) * (-18930955867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358381090038301721689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P03AtanDown ^ 2) = (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) := pow_two q11EdgeS003G020082P03AtanDown
  have hBridge10 : (q11EdgeS003G020082P03AtanDown ^ 2) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46029394102961238467781494198347695775497132346284580558605769 : Int) * (358381090038301721689 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (16496064432421825912278380939180250995060739189383257619530935952256028318107823841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P03AtanP3 * (q11EdgeS003G020082P03AtanDown ^ 2)) = N3.frac (16496064432421825912278380939180250995060739189383257619530935952256028318107823841) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16496064432421825912278380939180250995060739189383257619530935952256028318107823841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (16496064432421825912278380939180250995060739189383257619530935952256028318107823841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P03AtanP3 * (q11EdgeS003G020082P03AtanDown ^ 2)) = q11EdgeS003G020082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P03AtanDown ^ 2) 3 q11EdgeS003G020082P03AtanP3 q11EdgeS003G020082P03AtanP4 q11EdgeS003G020082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0dfe612c0d08f4a0 : q11EdgeS003G020082P03AtanP5 = N3.frac (5911877552633392979087003068759937132707456736314870039520675112189165947283343233978235317851420987449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G020082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P03AtanP5_exact : (q11EdgeS003G020082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G020082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G020082P03AtanP5 = N3.frac (5911877552633392979087003068759937132707456736314870039520675112189165947283343233978235317851420987449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0dfe612c0d08f4a0
  have hBridge2 : q11EdgeS003G020082P03AtanP4 = N3.frac (16496064432421825912278380939180250995060739189383257619530935952256028318107823841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3d4699b1b6778b46
  have hBridge3 : q11EdgeS003G020082P03AtanDown = N3.frac (-18930955867) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18930955867 : Int) * (-18930955867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358381090038301721689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P03AtanDown ^ 2) = (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) := pow_two q11EdgeS003G020082P03AtanDown
  have hBridge10 : (q11EdgeS003G020082P03AtanDown ^ 2) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16496064432421825912278380939180250995060739189383257619530935952256028318107823841 : Int) * (358381090038301721689 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (5911877552633392979087003068759937132707456736314870039520675112189165947283343233978235317851420987449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P03AtanP4 * (q11EdgeS003G020082P03AtanDown ^ 2)) = N3.frac (5911877552633392979087003068759937132707456736314870039520675112189165947283343233978235317851420987449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5911877552633392979087003068759937132707456736314870039520675112189165947283343233978235317851420987449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (5911877552633392979087003068759937132707456736314870039520675112189165947283343233978235317851420987449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P03AtanP4 * (q11EdgeS003G020082P03AtanDown ^ 2)) = q11EdgeS003G020082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P03AtanDown ^ 2) 4 q11EdgeS003G020082P03AtanP4 q11EdgeS003G020082P03AtanP5 q11EdgeS003G020082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_72abd6df88a64649 : q11EdgeS003G020082P03AtanP6 = N3.frac (2118705121485722834923958031548288206807905038698463374941103035968150907486745372671127667661384288958544519524445160081361) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G020082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P03AtanP6_exact : (q11EdgeS003G020082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G020082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G020082P03AtanP6 = N3.frac (2118705121485722834923958031548288206807905038698463374941103035968150907486745372671127667661384288958544519524445160081361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_72abd6df88a64649
  have hBridge2 : q11EdgeS003G020082P03AtanP5 = N3.frac (5911877552633392979087003068759937132707456736314870039520675112189165947283343233978235317851420987449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0dfe612c0d08f4a0
  have hBridge3 : q11EdgeS003G020082P03AtanDown = N3.frac (-18930955867) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18930955867 : Int) * (-18930955867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358381090038301721689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P03AtanDown ^ 2) = (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanDown) := pow_two q11EdgeS003G020082P03AtanDown
  have hBridge10 : (q11EdgeS003G020082P03AtanDown ^ 2) = N3.frac (358381090038301721689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5911877552633392979087003068759937132707456736314870039520675112189165947283343233978235317851420987449 : Int) * (358381090038301721689 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (2118705121485722834923958031548288206807905038698463374941103035968150907486745372671127667661384288958544519524445160081361 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P03AtanP5 * (q11EdgeS003G020082P03AtanDown ^ 2)) = N3.frac (2118705121485722834923958031548288206807905038698463374941103035968150907486745372671127667661384288958544519524445160081361) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2118705121485722834923958031548288206807905038698463374941103035968150907486745372671127667661384288958544519524445160081361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (2118705121485722834923958031548288206807905038698463374941103035968150907486745372671127667661384288958544519524445160081361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P03AtanP5 * (q11EdgeS003G020082P03AtanDown ^ 2)) = q11EdgeS003G020082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P03AtanDown ^ 2) 5 q11EdgeS003G020082P03AtanP5 q11EdgeS003G020082P03AtanP6 q11EdgeS003G020082P03AtanP5_exact hBridge19
def q11EdgeS003G020082P03AtanSeries : QI := ⟨((-158420699021289276086843684587336561663489079646633557436102844945527580058540955863569805102185066618018431558689694122235535458627347266007971727572003 : Rat) / (45045 * 2 ^ 494)), ((-158420699019193609309192235665378989364944641462830715064461295566069984532672657858098813209881052061887270222063997462372139532687627621037994463822813 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G020082P03AtanShifted : QI := ⟨((38717910240236649039714422347437115190267862687895770919692041688898724443780131228777368298453411567803342018127728061768606700102187798485190477768502699866939652941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((38717910240436507398313060659762962410951455698128488194429781910836180903391965504055704368671429357885182962658819054083691516071049891092359223051043878123472749747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G020082P03AtanPositive : QI := ⟨((306413441982430756901868933597588770691391519649091315107378192765543636138134793950680497807242133289914619251216431380944223953631016521581587574478041760153535183693 : Rat) / (4295825958251953125 * 2 ^ 494)), ((306413441982630615261566159124359804396939050528199291571510039263546277171890774516945746924140903754670828855220139528266296301727720499566298929639282476000863913139 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G020082P03AtanValue : QI := ⟨((766678188897 : Rat) / 549755813888), ((383339094449 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_a00ed47e952a2736 : q11EdgeS003G020082P03AtanSeries.lo = N3.frac (-158420699021289276086843684587336561663489079646633557436102844945527580058540955863569805102185066618018431558689694122235535458627347266007971727572003) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G020082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f5c590881f157f0 : q11EdgeS003G020082P03AtanSeries.hi = N3.frac (-158420699019193609309192235665378989364944641462830715064461295566069984532672657858098813209881052061887270222063997462372139532687627621037994463822813) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G020082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P03AtanSeries_exact : atser q11EdgeS003G020082P03AtanRatio = q11EdgeS003G020082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G020082P03AtanRatio q11EdgeS003G020082P03AtanDown q11EdgeS003G020082P03AtanUp q11EdgeS003G020082P03AtanH0 q11EdgeS003G020082P03AtanP6 q11EdgeS003G020082P03AtanSeries
    q11EdgeS003G020082P03AtanDown_exact q11EdgeS003G020082P03AtanUp_exact q11EdgeS003G020082P03AtanH0_exact q11EdgeS003G020082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P03AtanDown = N3.frac (-18930955867) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G020082P03AtanUp = N3.frac (-75723823467) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G020082P03AtanH0 = N3.frac (8519544181215604967631742470399662908851829882074333672841125214851662182247590053238005975149254215731451127628794333) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e08026eb92ad86bc
  have hBridge7 : q11EdgeS003G020082P03AtanP6 = N3.frac (2118705121485722834923958031548288206807905038698463374941103035968150907486745372671127667661384288958544519524445160081361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_72abd6df88a64649
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-18930955867 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18930955866 rfl
  have hBridge11 : q11EdgeS003G020082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-18930955867 : Int) * (8519544181215604967631742470399662908851829882074333672841125214851662182247590053238005975149254215731451127628794333 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-161283114901549268053942480215445572379150835139741025173987357944977709723722038164956871562632830295975798421008089876442701711 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanH0) = N3.frac (-161283114901549268053942480215445572379150835139741025173987357944977709723722038164956871562632830295975798421008089876442701711) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G020082P03AtanDown) = N3.frac (18930955867) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-18930955867) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (18930955867 : Int) * (2118705121485722834923958031548288206807905038698463374941103035968150907486745372671127667661384288958544519524445160081361 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (40109113150033092458539575796200837722477019234327537271725895298212778447227576537503585781620309074401381691671991153161995220294987 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G020082P03AtanDown) * q11EdgeS003G020082P03AtanP6) = N3.frac (40109113150033092458539575796200837722477019234327537271725895298212778447227576537503585781620309074401381691671991153161995220294987) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (40109113150033092458539575796200837722477019234327537271725895298212778447227576537503585781620309074401381691671991153161995220294987 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (40109113150033092458539575796200837722477019234327537271725895298212778447227576537503585781620309074401381691671991153161995220294987 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G020082P03AtanDown) * q11EdgeS003G020082P03AtanP6) / (13 : Rat)) = N3.frac (40109113150033092458539575796200837722477019234327537271725895298212778447227576537503585781620309074401381691671991153161995220294987) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-161283114901549268053942480215445572379150835139741025173987357944977709723722038164956871562632830295975798421008089876442701711 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (40109113150033092458539575796200837722477019234327537271725895298212778447227576537503585781620309074401381691671991153161995220294987 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-158420699021289276086843684587336561663489079646633557436102844945527580058540955863569805102185066618018431558689694122235535458627347266007971727572003 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanH0) - (((-q11EdgeS003G020082P03AtanDown) * q11EdgeS003G020082P03AtanP6) / (13 : Rat))) = N3.frac (-158420699021289276086843684587336561663489079646633557436102844945527580058540955863569805102185066618018431558689694122235535458627347266007971727572003) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-161283114901549268053942480215445572379150835139741025173987357944977709723722038164956871562632830295975798421008089876442701711 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (40109113150033092458539575796200837722477019234327537271725895298212778447227576537503585781620309074401381691671991153161995220294987 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-158420699021288998130689554858005823984228811974828140670359551055694286998086539249015165815079661718168964929947808520660412171728655853381095083312093 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanH0) + (((-q11EdgeS003G020082P03AtanDown) * q11EdgeS003G020082P03AtanP6) / (13 : Rat))) = N3.frac (-158420699021288998130689554858005823984228811974828140670359551055694286998086539249015165815079661718168964929947808520660412171728655853381095083312093) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-75723823467 : Int) * 274877906944 - (-18930955867 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G020082P03AtanUp - q11EdgeS003G020082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-158420699021288998130689554858005823984228811974828140670359551055694286998086539249015165815079661718168964929947808520660412171728655853381095083312093 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-158420699019193609309192235665378989364944641462830715064461295566069984532672657858098813209881052061887270222063997462372139532687627621037994463822813 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanH0) + (((-q11EdgeS003G020082P03AtanDown) * q11EdgeS003G020082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G020082P03AtanUp - q11EdgeS003G020082P03AtanDown)) = N3.frac (-158420699019193609309192235665378989364944641462830715064461295566069984532672657858098813209881052061887270222063997462372139532687627621037994463822813) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G020082P03AtanSeries.lo = N3.frac (-158420699021289276086843684587336561663489079646633557436102844945527580058540955863569805102185066618018431558689694122235535458627347266007971727572003) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a00ed47e952a2736
  have hBridge53 : q11EdgeS003G020082P03AtanSeries.hi = N3.frac (-158420699019193609309192235665378989364944641462830715064461295566069984532672657858098813209881052061887270222063997462372139532687627621037994463822813) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8f5c590881f157f0
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-158420699021289276086843684587336561663489079646633557436102844945527580058540955863569805102185066618018431558689694122235535458627347266007971727572003 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-158420699021289276086843684587336561663489079646633557436102844945527580058540955863569805102185066618018431558689694122235535458627347266007971727572003 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanH0) - (((-q11EdgeS003G020082P03AtanDown) * q11EdgeS003G020082P03AtanP6) / (13 : Rat))) = q11EdgeS003G020082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-158420699019193609309192235665378989364944641462830715064461295566069984532672657858098813209881052061887270222063997462372139532687627621037994463822813 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-158420699019193609309192235665378989364944641462830715064461295566069984532672657858098813209881052061887270222063997462372139532687627621037994463822813 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G020082P03AtanDown * q11EdgeS003G020082P03AtanH0) + (((-q11EdgeS003G020082P03AtanDown) * q11EdgeS003G020082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G020082P03AtanUp - q11EdgeS003G020082P03AtanDown)) = q11EdgeS003G020082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e5aa85b064e8e3b3 : q11EdgeS003G020082P03AtanShifted.lo = N3.frac (38717910240236649039714422347437115190267862687895770919692041688898724443780131228777368298453411567803342018127728061768606700102187798485190477768502699866939652941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G020082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44ef3e1507847122 : q11EdgeS003G020082P03AtanShifted.hi = N3.frac (38717910240436507398313060659762962410951455698128488194429781910836180903391965504055704368671429357885182962658819054083691516071049891092359223051043878123472749747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G020082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P03AtanShifted_exact : atanS q11EdgeS003G020082P03AtanReduced = q11EdgeS003G020082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G020082P03AtanReduced q11EdgeS003G020082P03AtanRatio q11EdgeS003G020082P03AtanIndex q11EdgeS003G020082P03AtanSeries q11EdgeS003G020082P03AtanShifted
    q11EdgeS003G020082P03AtanIndex_exact q11EdgeS003G020082P03AtanRatio_exact q11EdgeS003G020082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G020082P03AtanSeries.lo = N3.frac (-158420699021289276086843684587336561663489079646633557436102844945527580058540955863569805102185066618018431558689694122235535458627347266007971727572003) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a00ed47e952a2736
  have hBridge9 : q11EdgeS003G020082P03AtanSeries.hi = N3.frac (-158420699019193609309192235665378989364944641462830715064461295566069984532672657858098813209881052061887270222063997462372139532687627621037994463822813) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8f5c590881f157f0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-158420699021289276086843684587336561663489079646633557436102844945527580058540955863569805102185066618018431558689694122235535458627347266007971727572003 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (38717910240236649039714422347437115190267862687895770919692041688898724443780131228777368298453411567803342018127728061768606700102187798485190477768502699866939652941 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G020082P03AtanSeries.lo) = N3.frac (38717910240236649039714422347437115190267862687895770919692041688898724443780131228777368298453411567803342018127728061768606700102187798485190477768502699866939652941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-158420699019193609309192235665378989364944641462830715064461295566069984532672657858098813209881052061887270222063997462372139532687627621037994463822813 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (38717910240436507398313060659762962410951455698128488194429781910836180903391965504055704368671429357885182962658819054083691516071049891092359223051043878123472749747 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G020082P03AtanSeries.hi) = N3.frac (38717910240436507398313060659762962410951455698128488194429781910836180903391965504055704368671429357885182962658819054083691516071049891092359223051043878123472749747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G020082P03AtanShifted.lo = N3.frac (38717910240236649039714422347437115190267862687895770919692041688898724443780131228777368298453411567803342018127728061768606700102187798485190477768502699866939652941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e5aa85b064e8e3b3
  have hBridge21 : q11EdgeS003G020082P03AtanShifted.hi = N3.frac (38717910240436507398313060659762962410951455698128488194429781910836180903391965504055704368671429357885182962658819054083691516071049891092359223051043878123472749747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_44ef3e1507847122
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (38717910240236649039714422347437115190267862687895770919692041688898724443780131228777368298453411567803342018127728061768606700102187798485190477768502699866939652941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (38717910240236649039714422347437115190267862687895770919692041688898724443780131228777368298453411567803342018127728061768606700102187798485190477768502699866939652941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G020082P03AtanSeries.lo) = q11EdgeS003G020082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (38717910240436507398313060659762962410951455698128488194429781910836180903391965504055704368671429357885182962658819054083691516071049891092359223051043878123472749747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (38717910240436507398313060659762962410951455698128488194429781910836180903391965504055704368671429357885182962658819054083691516071049891092359223051043878123472749747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G020082P03AtanSeries.hi) = q11EdgeS003G020082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G020082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_61945e51d049f930 : q11EdgeS003G020082P03AtanPositive.lo = N3.frac (306413441982430756901868933597588770691391519649091315107378192765543636138134793950680497807242133289914619251216431380944223953631016521581587574478041760153535183693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G020082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2890c184733d73ee : q11EdgeS003G020082P03AtanPositive.hi = N3.frac (306413441982630615261566159124359804396939050528199291571510039263546277171890774516945746924140903754670828855220139528266296301727720499566298929639282476000863913139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G020082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P03AtanPositive_exact : atanP q11EdgeS003G020082P03AtanMagnitude = q11EdgeS003G020082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G020082P03AtanMagnitude q11EdgeS003G020082P03AtanReduced q11EdgeS003G020082P03AtanShifted q11EdgeS003G020082P03AtanPositive
    q11EdgeS003G020082P03AtanReduced_exact q11EdgeS003G020082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P03AtanMagnitude = N3.frac (552115526113559185911) (98311762431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98311762431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98311762431249999999 rfl
  have hInt7 : (1 : Int) * 98311762431250000000 < (552115526113559185911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 453803763682309185910 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G020082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G020082P03AtanShifted.lo = N3.frac (38717910240236649039714422347437115190267862687895770919692041688898724443780131228777368298453411567803342018127728061768606700102187798485190477768502699866939652941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e5aa85b064e8e3b3
  have hBridge24 : q11EdgeS003G020082P03AtanShifted.hi = N3.frac (38717910240436507398313060659762962410951455698128488194429781910836180903391965504055704368671429357885182962658819054083691516071049891092359223051043878123472749747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_44ef3e1507847122
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (38717910240436507398313060659762962410951455698128488194429781910836180903391965504055704368671429357885182962658819054083691516071049891092359223051043878123472749747 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (306413441982430756901868933597588770691391519649091315107378192765543636138134793950680497807242133289914619251216431380944223953631016521581587574478041760153535183693 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082P03AtanShifted.hi) = N3.frac (306413441982430756901868933597588770691391519649091315107378192765543636138134793950680497807242133289914619251216431380944223953631016521581587574478041760153535183693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (38717910240236649039714422347437115190267862687895770919692041688898724443780131228777368298453411567803342018127728061768606700102187798485190477768502699866939652941 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (306413441982630615261566159124359804396939050528199291571510039263546277171890774516945746924140903754670828855220139528266296301727720499566298929639282476000863913139 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082P03AtanShifted.lo) = N3.frac (306413441982630615261566159124359804396939050528199291571510039263546277171890774516945746924140903754670828855220139528266296301727720499566298929639282476000863913139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G020082P03AtanPositive.lo = N3.frac (306413441982430756901868933597588770691391519649091315107378192765543636138134793950680497807242133289914619251216431380944223953631016521581587574478041760153535183693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_61945e51d049f930
  have hBridge46 : q11EdgeS003G020082P03AtanPositive.hi = N3.frac (306413441982630615261566159124359804396939050528199291571510039263546277171890774516945746924140903754670828855220139528266296301727720499566298929639282476000863913139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2890c184733d73ee
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (306413441982430756901868933597588770691391519649091315107378192765543636138134793950680497807242133289914619251216431380944223953631016521581587574478041760153535183693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (306413441982430756901868933597588770691391519649091315107378192765543636138134793950680497807242133289914619251216431380944223953631016521581587574478041760153535183693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082P03AtanShifted.hi) = q11EdgeS003G020082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (306413441982630615261566159124359804396939050528199291571510039263546277171890774516945746924140903754670828855220139528266296301727720499566298929639282476000863913139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (306413441982630615261566159124359804396939050528199291571510039263546277171890774516945746924140903754670828855220139528266296301727720499566298929639282476000863913139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082P03AtanShifted.lo) = q11EdgeS003G020082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G020082P03AtanValue_exact : atanI q11EdgeS003G020082P03AtanArgument = q11EdgeS003G020082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G020082P03AtanArgument q11EdgeS003G020082P03AtanMagnitude q11EdgeS003G020082P03AtanPositive q11EdgeS003G020082P03AtanValue
    q11EdgeS003G020082P03AtanMagnitude_exact q11EdgeS003G020082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P03AtanArgument = N3.frac (552115526113559185911) (98311762431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98311762431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98311762431249999999 rfl
  have hInt7 : (0 : Int) * 98311762431250000000 ≤ (552115526113559185911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 552115526113559185911 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G020082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082P03AtanPositive.lo = N3.frac (306413441982430756901868933597588770691391519649091315107378192765543636138134793950680497807242133289914619251216431380944223953631016521581587574478041760153535183693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_61945e51d049f930
  have hBridge10 : q11EdgeS003G020082P03AtanPositive.hi = N3.frac (306413441982630615261566159124359804396939050528199291571510039263546277171890774516945746924140903754670828855220139528266296301727720499566298929639282476000863913139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2890c184733d73ee
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1533356377794 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (306413441982430756901868933597588770691391519649091315107378192765543636138134793950680497807242133289914619251216431380944223953631016521581587574478041760153535183693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 55085556419422365763052317098806520055956664635420080061410752590494497961630778393259228800814532310877795566897139822736386228694256127631810043317645503177601056768 rfl
  have hInt13 : (306413441982430756901868933597588770691391519649091315107378192765543636138134793950680497807242133289914619251216431380944223953631016521581587574478041760153535183693 : Int) * 1099511627776 < ((1533356377794 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 164631886469614931209735256676245317822864590577616834767418505606888111374519756541614503093708898690519710858671237252772135747045651390527316484682354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS003G020082P03AtanPositive.lo) = N3.frac (1533356377794) 1099511627776 := root129_rdn_cert (1533356377794 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1533356377796 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (306413441982630615261566159124359804396939050528199291571510039263546277171890774516945746924140903754670828855220139528266296301727720499566298929639282476000863913139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 55114703925722822241263078156481440402770882365486586932030470165161444214806532961899119623383162011441800943453745536673350547338798764319321940381535917718963748863 rfl
  have hInt17 : (306413441982630615261566159124359804396939050528199291571510039263546277171890774516945746924140903754670828855220139528266296301727720499566298929639282476000863913139 : Int) * 1099511627776 ≤ (1533356377796 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 164602738963314474731524495618570397476050372847550327896798788032221165121344001972974612271140268989955705482114631538835171428401108753839804587618464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS003G020082P03AtanPositive.hi) = N3.frac (1533356377796) 1099511627776 := root129_rup_cert (1533356377796 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G020082P03AtanValue.lo = N3.frac (766678188897) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G020082P03AtanValue.hi = N3.frac (383339094449) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1533356377794 : Int) * 549755813888 = (766678188897 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G020082P03AtanPositive.lo) = q11EdgeS003G020082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1533356377796 : Int) * 274877906944 = (383339094449 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G020082P03AtanPositive.hi) = q11EdgeS003G020082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G020082P03 : EV := ⟨⟨((-353889786193 : Rat) / 1099511627776), ((-353889786181 : Rat) / 1099511627776)⟩, ⟨((1244785656587 : Rat) / 2199023255552), ((1244785656599 : Rat) / 2199023255552)⟩, ⟨((766678188897 : Rat) / 549755813888), ((383339094449 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G020082P03AtU_exact : edge q11EdgeS003G020082P03U q11EdgeS003G020082Y = q11EdgeS003G020082P03 := by
  refine q11Edge082_exact q11EdgeS003G020082P03U q11EdgeS003G020082Y q11EdgeS003G020082P03LogArgument q11EdgeS003G020082P03AtanArgument q11EdgeS003G020082P03LogValue q11EdgeS003G020082P03AtanValue q11EdgeS003G020082P03
    q11EdgeS003G020082P03LogArgument_exact q11EdgeS003G020082P03AtanArgument_exact q11EdgeS003G020082P03LogValue_exact q11EdgeS003G020082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P03U = N3.frac (552115526113559185911) (318397799131115601250) := rfl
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
  have hInt17 : 0 < (318397799131115601250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318397799131115601249 rfl
  have hInt18 : (0 : Int) * 318397799131115601250 ≤ (552115526113559185911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 552115526113559185911 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G020082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254718239304892481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254718239304892480 rfl
  have hInt22 : (0 : Int) * 254718239304892481 ≤ (78649409945000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78649409945000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G020082P03LogValue.lo = N3.frac (1244785656587) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G020082P03LogValue.hi = N3.frac (1244785656599) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1244785656587 : Int) * (2199023255552 : Int) = (1244785656587 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P03LogValue.lo) = N3.frac (1244785656587) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1244785656599 : Int) * (2199023255552 : Int) = (1244785656599 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P03LogValue.hi) = N3.frac (1244785656599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G020082P03AtanValue.lo = N3.frac (766678188897) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G020082P03AtanValue.hi = N3.frac (383339094449) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1244785656587 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-954237598965 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P03LogValue.lo) - (1 : Rat)) = N3.frac (-954237598965) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (318397799131115601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (140032832961179517272486576128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (552115526113559185911 : Int) * (-954237598965 : Int) * (140032832961179517272486576128000 : Int) = (-105369878797980095098826539236423 : Int) * 318397799131115601250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P03LogValue.lo) - (1 : Rat))) = N3.frac (-105369878797980095098826539236423) (140032832961179517272486576128000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2188013015018429957382602752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (78649409945000000 : Int) * (766678188897 : Int) * (2188013015018429957382602752 : Int) = (942168549600785943447890625 : Int) * 254718239304892481 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G020082Y * q11EdgeS003G020082P03AtanValue.lo) = N3.frac (942168549600785943447890625) (2188013015018429957382602752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (140032832961179517272486576128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2188013015018429957382602752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (140032832961179517272486576128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-105369878797980095098826539236423 : Int) * 2188013015018429957382602752 + (942168549600785943447890625 : Int) * 140032832961179517272486576128000) * (140032832961179517272486576128000 : Int) = (-45071091623529794718161539236423 : Int) * 140032832961179517272486576128000 * 2188013015018429957382602752 := rfl
  have hBridge57 : ((q11EdgeS003G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P03AtanValue.lo)) = N3.frac (-45071091623529794718161539236423) (140032832961179517272486576128000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1244785656599 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-954237598953 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P03LogValue.hi) - (1 : Rat)) = N3.frac (-954237598953) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (318397799131115601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (700164164805897586362432880640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (552115526113559185911 : Int) * (-954237598953 : Int) * (700164164805897586362432880640000 : Int) = (-526849393983275089180769985951183 : Int) * 318397799131115601250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P03LogValue.hi) - (1 : Rat))) = N3.frac (-526849393983275089180769985951183) (700164164805897586362432880640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1094006507509214978691301376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (78649409945000000 : Int) * (383339094449 : Int) * (1094006507509214978691301376 : Int) = (471084274801007420239140625 : Int) * 254718239304892481 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G020082Y * q11EdgeS003G020082P03AtanValue.hi) = N3.frac (471084274801007420239140625) (1094006507509214978691301376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (700164164805897586362432880640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1094006507509214978691301376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (700164164805897586362432880640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-526849393983275089180769985951183 : Int) * 1094006507509214978691301376 + (471084274801007420239140625 : Int) * 700164164805897586362432880640000) * (700164164805897586362432880640000 : Int) = (-225355458110630340227719985951183 : Int) * 700164164805897586362432880640000 * 1094006507509214978691301376 := rfl
  have hBridge77 : ((q11EdgeS003G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P03AtanValue.hi)) = N3.frac (-225355458110630340227719985951183) (700164164805897586362432880640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (140032832961179517272486576128000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-353889786193 : Int) * 140032832961179517272486576128000 ≤ (-45071091623529794718161539236423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3419263250303791443392963018752 rfl
  have hInt80 : (-45071091623529794718161539236423 : Int) * 1099511627776 < ((-353889786193 : Int)+1) * 140032832961179517272486576128000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136613569710875725829093613109247 rfl
  have hBridge81 : (rdn ((q11EdgeS003G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P03AtanValue.lo))) = N3.frac (-353889786193) 1099511627776 := root129_rdn_cert (-353889786193 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (700164164805897586362432880640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-353889786181 : Int)-1) * 700164164805897586362432880640000 < (-225355458110630340227719985951183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32359497198155016702855313620991 rfl
  have hInt84 : (-225355458110630340227719985951183 : Int) * 1099511627776 ≤ (-353889786181 : Int) * 700164164805897586362432880640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 667804667607742569659577567019008 rfl
  have hBridge85 : (rup ((q11EdgeS003G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P03AtanValue.hi))) = N3.frac (-353889786181) 1099511627776 := root129_rup_cert (-353889786181 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G020082P03.g.lo = N3.frac (-353889786193) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-353889786193 : Int) * 1099511627776 = (-353889786193 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P03AtanValue.lo))) = q11EdgeS003G020082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G020082P03.g.hi = N3.frac (-353889786181) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-353889786181 : Int) * 1099511627776 = (-353889786181 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P03AtanValue.hi))) = q11EdgeS003G020082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G020082P03.l.lo = N3.frac (1244785656587) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1244785656587 : Int) * 2199023255552 = (1244785656587 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P03LogValue.lo) = q11EdgeS003G020082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G020082P03.l.hi = N3.frac (1244785656599) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1244785656599 : Int) * 2199023255552 = (1244785656599 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P03LogValue.hi) = q11EdgeS003G020082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G020082P03.a.lo = N3.frac (766678188897) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (766678188897 : Int) * 549755813888 = (766678188897 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G020082P03AtanValue.lo = q11EdgeS003G020082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G020082P03.a.hi = N3.frac (383339094449) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (383339094449 : Int) * 274877906944 = (383339094449 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G020082P03AtanValue.hi = q11EdgeS003G020082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G020082P03_exact : edge (q11EdgeS003G020082X - pinnedEdge 3) q11EdgeS003G020082Y = q11EdgeS003G020082P03 := by
  rw [q11EdgeS003G020082P03U_exact]
  exact q11EdgeS003G020082P03AtU_exact

end Li2Lean.P0.Q11Data
end
