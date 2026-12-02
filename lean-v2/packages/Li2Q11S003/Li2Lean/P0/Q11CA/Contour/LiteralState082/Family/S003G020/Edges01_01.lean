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
def q11EdgeS003G020082P01U : Rat := ((1263429951792676172447 : Rat) / 636795598262231202500)
def q11EdgeS003G020082P01LogArgument : Rat := ((1634916053616198192699403284559226081967809 : Rat) / 405508633966152954889258393564596006250000)
def q11EdgeS003G020082P01AtanArgument : Rat := ((1263429951792676172447 : Rat) / 196623524862500000000)
theorem q11EdgeS003G020082P01U_exact : q11EdgeS003G020082X - pinnedEdge 1 = q11EdgeS003G020082P01U := by
  have hBridge1 : q11EdgeS003G020082X = N3.frac (3004456602282025746769) (1273591196524462405000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (636795598262231202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004456602282025746769 : Int) * 32 - (12 : Int) * 1273591196524462405000) * (636795598262231202500 : Int) = (1263429951792676172447 : Int) * 1273591196524462405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G020082X - pinnedEdge 1) = N3.frac (1263429951792676172447) (636795598262231202500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G020082P01U = N3.frac (1263429951792676172447) (636795598262231202500) := rfl
  have hInt9 : (636795598262231202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (636795598262231202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1263429951792676172447 : Int) * 636795598262231202500 = (1263429951792676172447 : Int) * 636795598262231202500 := rfl
  have hBridge12 : (q11EdgeS003G020082X - pinnedEdge 1) = q11EdgeS003G020082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G020082P01LogArgument_exact : q11EdgeS003G020082P01U ^ 2 + q11EdgeS003G020082Y ^ 2 = q11EdgeS003G020082P01LogArgument := by
  have hBridge1 : q11EdgeS003G020082P01U = N3.frac (1263429951792676172447) (636795598262231202500) := rfl
  have hInt2 : (636795598262231202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (636795598262231202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (405508633966152954889258393564596006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1263429951792676172447 : Int) * (1263429951792676172447 : Int) * (405508633966152954889258393564596006250000 : Int) = (1596255243086844037055497034559226081967809 : Int) * 636795598262231202500 * 636795598262231202500 := rfl
  have hBridge6 : (q11EdgeS003G020082P01U * q11EdgeS003G020082P01U) = N3.frac (1596255243086844037055497034559226081967809) (405508633966152954889258393564596006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P01U ^ 2) = (q11EdgeS003G020082P01U * q11EdgeS003G020082P01U) := pow_two q11EdgeS003G020082P01U
  have hBridge8 : (q11EdgeS003G020082P01U ^ 2) = N3.frac (1596255243086844037055497034559226081967809) (405508633966152954889258393564596006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
  have hInt10 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64881381434584472782281342970335361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (78649409945000000 : Int) * (78649409945000000 : Int) * (64881381434584472782281342970335361 : Int) = (6185729684696664903025000000000000 : Int) * 254718239304892481 * 254718239304892481 := rfl
  have hBridge14 : (q11EdgeS003G020082Y * q11EdgeS003G020082Y) = N3.frac (6185729684696664903025000000000000) (64881381434584472782281342970335361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G020082Y ^ 2) = (q11EdgeS003G020082Y * q11EdgeS003G020082Y) := pow_two q11EdgeS003G020082Y
  have hBridge16 : (q11EdgeS003G020082Y ^ 2) = N3.frac (6185729684696664903025000000000000) (64881381434584472782281342970335361) := hBridge15.trans hBridge14
  have hInt17 : (405508633966152954889258393564596006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64881381434584472782281342970335361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (405508633966152954889258393564596006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1596255243086844037055497034559226081967809 : Int) * 64881381434584472782281342970335361 + (6185729684696664903025000000000000 : Int) * 405508633966152954889258393564596006250000) * (405508633966152954889258393564596006250000 : Int) = (1634916053616198192699403284559226081967809 : Int) * 405508633966152954889258393564596006250000 * 64881381434584472782281342970335361 := rfl
  have hBridge21 : ((q11EdgeS003G020082P01U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = N3.frac (1634916053616198192699403284559226081967809) (405508633966152954889258393564596006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G020082P01LogArgument = N3.frac (1634916053616198192699403284559226081967809) (405508633966152954889258393564596006250000) := rfl
  have hInt23 : (405508633966152954889258393564596006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (405508633966152954889258393564596006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1634916053616198192699403284559226081967809 : Int) * 405508633966152954889258393564596006250000 = (1634916053616198192699403284559226081967809 : Int) * 405508633966152954889258393564596006250000 := rfl
  have hBridge26 : ((q11EdgeS003G020082P01U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = q11EdgeS003G020082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G020082P01AtanArgument_exact : q11EdgeS003G020082P01U / q11EdgeS003G020082Y = q11EdgeS003G020082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G020082P01U = N3.frac (1263429951792676172447) (636795598262231202500) := rfl
  have hBridge2 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
  have hInt3 : (636795598262231202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (196623524862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78649409945000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1263429951792676172447 : Int) * 254718239304892481 * (196623524862500000000 : Int) = (1263429951792676172447 : Int) * 636795598262231202500 * (78649409945000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G020082P01U / q11EdgeS003G020082Y) = N3.frac (1263429951792676172447) (196623524862500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G020082P01AtanArgument = N3.frac (1263429951792676172447) (196623524862500000000) := rfl
  have hInt10 : (196623524862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (196623524862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1263429951792676172447 : Int) * 196623524862500000000 = (1263429951792676172447 : Int) * 196623524862500000000 := rfl
  have hBridge13 : (q11EdgeS003G020082P01U / q11EdgeS003G020082Y) = q11EdgeS003G020082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G020082P01LogK : Int := 2
def q11EdgeS003G020082P01LogDown : Rat := ((554121743909 : Rat) / 549755813888)
def q11EdgeS003G020082P01LogUp : Rat := ((1108243487819 : Rat) / 1099511627776)
def q11EdgeS003G020082P01LogY : Rat := ((4365930021 : Rat) / 1103877557797)
theorem q11EdgeS003G020082P01LogK_exact : logRed q11EdgeS003G020082P01LogArgument = q11EdgeS003G020082P01LogK := by
  have hBridge1 : q11EdgeS003G020082P01LogArgument = N3.frac (1634916053616198192699403284559226081967809) (405508633966152954889258393564596006250000) := rfl
  have hInt2 : (405508633966152954889258393564596006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (72960873607444376113457991953301970485089 : Int) * 1634916053616198192699403284559226081967809 + (-294161193018222335648361010269202388054946 : Int) * 405508633966152954889258393564596006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G020082P01LogArgument.num = (1634916053616198192699403284559226081967809 : Int) ∧ q11EdgeS003G020082P01LogArgument.den = (405508633966152954889258393564596006250000 : Nat) := N3.canonical hInt2 (72960873607444376113457991953301970485089) (-294161193018222335648361010269202388054946) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1634916053616198192699403284559226081967809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1634916053616198192699403284559226081967809 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1634916053616198192699403284559226081967809 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 405508633966152954889258393564596006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (405508633966152954889258393564596006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 405508633966152954889258393564596006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (405508633966152954889258393564596006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1634916053616198192699403284559226081967809 : Int) * 1 * (1622034535864611819557033574258384025000000 : Int) = (1634916053616198192699403284559226081967809 : Int) * 405508633966152954889258393564596006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G020082P01LogArgument / pow2z (2 : Int)) = N3.frac (1634916053616198192699403284559226081967809) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1634916053616198192699403284559226081967809 : Int) * 3 ≤ (4 : Int) * 1622034535864611819557033574258384025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1583389982609852700129924443355857854096573 rfl
  have hBridge42 : (q11EdgeS003G020082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1622034535864611819557033574258384025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1622034535864611819557033574258384024999999 rfl
  have hInt45 : (2 : Int) * 1622034535864611819557033574258384025000000 ≤ (1634916053616198192699403284559226081967809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1660679089119370938984142705160910195903427 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G020082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G020082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G020082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1634916053616198192699403284559226081967809 : Int) - (Nat.log2 405508633966152954889258393564596006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G020082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G020082P01LogDown_exact : rdn (q11EdgeS003G020082P01LogArgument / pow2z q11EdgeS003G020082P01LogK) = q11EdgeS003G020082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G020082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G020082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P01LogArgument = N3.frac (1634916053616198192699403284559226081967809) (405508633966152954889258393564596006250000) := rfl
  have hInt10 : (405508633966152954889258393564596006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1634916053616198192699403284559226081967809 : Int) * 1 * (1622034535864611819557033574258384025000000 : Int) = (1634916053616198192699403284559226081967809 : Int) * 405508633966152954889258393564596006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P01LogArgument / pow2z q11EdgeS003G020082P01LogK) = N3.frac (1634916053616198192699403284559226081967809) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1622034535864611819557033574258384025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1108243487818 : Int) * 1622034535864611819557033574258384025000000 ≤ (1634916053616198192699403284559226081967809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 811952870996072759757181468767167372262784 rfl
  have hInt18 : (1634916053616198192699403284559226081967809 : Int) * 1099511627776 < ((1108243487818 : Int)+1) * 1622034535864611819557033574258384025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 810081664868539059799852105491216652737215 rfl
  have hBridge19 : (rdn (q11EdgeS003G020082P01LogArgument / pow2z q11EdgeS003G020082P01LogK)) = N3.frac (1108243487818) 1099511627776 := root129_rdn_cert (1108243487818 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082P01LogDown = N3.frac (554121743909) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1108243487818 : Int) * 549755813888 = (554121743909 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G020082P01LogArgument / pow2z q11EdgeS003G020082P01LogK)) = q11EdgeS003G020082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082P01LogUp_exact : rup (q11EdgeS003G020082P01LogArgument / pow2z q11EdgeS003G020082P01LogK) = q11EdgeS003G020082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G020082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G020082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P01LogArgument = N3.frac (1634916053616198192699403284559226081967809) (405508633966152954889258393564596006250000) := rfl
  have hInt10 : (405508633966152954889258393564596006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1634916053616198192699403284559226081967809 : Int) * 1 * (1622034535864611819557033574258384025000000 : Int) = (1634916053616198192699403284559226081967809 : Int) * 405508633966152954889258393564596006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P01LogArgument / pow2z q11EdgeS003G020082P01LogK) = N3.frac (1634916053616198192699403284559226081967809) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1622034535864611819557033574258384025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1108243487819 : Int)-1) * 1622034535864611819557033574258384025000000 < (1634916053616198192699403284559226081967809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 811952870996072759757181468767167372262783 rfl
  have hInt18 : (1634916053616198192699403284559226081967809 : Int) * 1099511627776 ≤ (1108243487819 : Int) * 1622034535864611819557033574258384025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 810081664868539059799852105491216652737216 rfl
  have hBridge19 : (rup (q11EdgeS003G020082P01LogArgument / pow2z q11EdgeS003G020082P01LogK)) = N3.frac (1108243487819) 1099511627776 := root129_rup_cert (1108243487819 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082P01LogUp = N3.frac (1108243487819) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1108243487819 : Int) * 1099511627776 = (1108243487819 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G020082P01LogArgument / pow2z q11EdgeS003G020082P01LogK)) = q11EdgeS003G020082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082P01LogY_exact : logCoordinate q11EdgeS003G020082P01LogDown = q11EdgeS003G020082P01LogY := by
  have hBridge1 : q11EdgeS003G020082P01LogDown = N3.frac (554121743909) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((554121743909 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (4365930021 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G020082P01LogDown - (1 : Rat)) = N3.frac (4365930021) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((554121743909 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1103877557797 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G020082P01LogDown + (1 : Rat)) = N3.frac (1103877557797) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4365930021 : Int) * 549755813888 * (1103877557797 : Int) = (4365930021 : Int) * 549755813888 * (1103877557797 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G020082P01LogDown - (1 : Rat)) / (q11EdgeS003G020082P01LogDown + (1 : Rat))) = N3.frac (4365930021) (1103877557797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G020082P01LogDown = ((q11EdgeS003G020082P01LogDown - (1 : Rat)) / (q11EdgeS003G020082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G020082P01LogDown = N3.frac (4365930021) (1103877557797) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G020082P01LogY = N3.frac (4365930021) (1103877557797) := rfl
  have hInt23 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4365930021 : Int) * 1103877557797 = (4365930021 : Int) * 1103877557797 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G020082P01LogDown = q11EdgeS003G020082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G020082P01LogH0 : Rat := ((147765822261563100992945076812388916076965475653162246346572093918238203185638366558079694222219363698625897491437762553844 : Rat) / 147765051772844346285864447992618019992799264847946776268055978037788238276110871686398840656067440254693852264979824677695)
def q11EdgeS003G020082P01LogH1 : Rat := ((121264588754741722234448535518038003992483446745777772883365080342951492155302664891460873019302967 : Rat) / 363790351827944986782605435164000894887451540734820008955743989201173700767523335936666476704930565)
def q11EdgeS003G020082P01LogH2 : Rat := ((19903202525241080789684468244980840986818149069802498888251321423735037344 : Rat) / 99514900697109013966233836192177547401615386891408129773253110220873058095)
def q11EdgeS003G020082P01LogH3 : Rat := ((2333369653416728570303243164433929161627880513345 : Rat) / 16333388850464957638200960365356530847132656294491)
def q11EdgeS003G020082P01LogH4 : Rat := ((13404173840791094251969268 : Rat) / 120636020598179038473827691)
def q11EdgeS003G020082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082P01LogP1 : Rat := ((19061344948269060441 : Rat) / 1218545662607869075493209)
def q11EdgeS003G020082P01LogP2 : Rat := ((363334871236902430459596397656911114481 : Rat) / 1484853531860450694381905487759684622466605117681)
def q11EdgeS003G020082P01LogP3 : Rat := ((6925651312381519694695628296009992548733038863148059346121 : Rat) / 1809361830856527526658797021675955407302097943480147814059147458561328329)
def q11EdgeS003G020082P01LogP4 : Rat := ((132012228656736469077370617267140911136406681270323749820976462242669487899361 : Rat) / 2204790011078454465349123849478793302348191155968606114883296904249537580409232339010099858817761)
def q11EdgeS003G020082P01LogP5 : Rat := ((2516330627815823789475070988559398174296401581265035223792425341335826391185864431209674234278201 : Rat) / 2686637304960806296106626327138509454414532088144486841237381418868877059565652212479978921019408004630797313908724085049)
def q11EdgeS003G020082P01LogP6 : Rat := ((47964646100691866092390792375292503946233235363096275286246063895932953607835141682763324691112044170819778077746641 : Rat) / 3273790234960485326895108933400548928167601028883639466086438479396368196734900604423973473902864246655537502944307680065509663842564856937932241)
theorem q11EdgeS003G020082P01LogH6_exact : hsum (q11EdgeS003G020082P01LogY ^ 2) 6 0 = q11EdgeS003G020082P01LogH6 := by
  have hBridge1 : q11EdgeS003G020082P01LogY = N3.frac (4365930021) (1103877557797) := rfl
  have hInt2 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4365930021 : Int) * (4365930021 : Int) * (1218545662607869075493209 : Int) = (19061344948269060441 : Int) * 1103877557797 * 1103877557797 := rfl
  have hBridge6 : (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) = N3.frac (19061344948269060441) (1218545662607869075493209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P01LogY ^ 2) = (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) := pow_two q11EdgeS003G020082P01LogY
  have hBridge8 : (q11EdgeS003G020082P01LogY ^ 2) = N3.frac (19061344948269060441) (1218545662607869075493209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G020082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G020082P01LogH5_exact : hsum (q11EdgeS003G020082P01LogY ^ 2) 5 1 = q11EdgeS003G020082P01LogH5 := by
  have hBridge1 : q11EdgeS003G020082P01LogY = N3.frac (4365930021) (1103877557797) := rfl
  have hInt2 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4365930021 : Int) * (4365930021 : Int) * (1218545662607869075493209 : Int) = (19061344948269060441 : Int) * 1103877557797 * 1103877557797 := rfl
  have hBridge6 : (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) = N3.frac (19061344948269060441) (1218545662607869075493209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P01LogY ^ 2) = (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) := pow_two q11EdgeS003G020082P01LogY
  have hBridge8 : (q11EdgeS003G020082P01LogY ^ 2) = N3.frac (19061344948269060441) (1218545662607869075493209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19061344948269060441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1218545662607869075493209 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G020082P01LogY ^ 2) * q11EdgeS003G020082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082P01LogY ^ 2) * q11EdgeS003G020082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082P01LogY ^ 2) * q11EdgeS003G020082P01LogH6)) = q11EdgeS003G020082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P01LogY ^ 2) 5 0 q11EdgeS003G020082P01LogH6 q11EdgeS003G020082P01LogH5 q11EdgeS003G020082P01LogH6_exact hBridge32
theorem q11EdgeS003G020082P01LogH4_exact : hsum (q11EdgeS003G020082P01LogY ^ 2) 4 2 = q11EdgeS003G020082P01LogH4 := by
  have hBridge1 : q11EdgeS003G020082P01LogY = N3.frac (4365930021) (1103877557797) := rfl
  have hInt2 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4365930021 : Int) * (4365930021 : Int) * (1218545662607869075493209 : Int) = (19061344948269060441 : Int) * 1103877557797 * 1103877557797 := rfl
  have hBridge6 : (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) = N3.frac (19061344948269060441) (1218545662607869075493209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P01LogY ^ 2) = (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) := pow_two q11EdgeS003G020082P01LogY
  have hBridge8 : (q11EdgeS003G020082P01LogY ^ 2) = N3.frac (19061344948269060441) (1218545662607869075493209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P01LogH4 = N3.frac (13404173840791094251969268) (120636020598179038473827691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13404002288686559830425299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19061344948269060441 : Int) * (1 : Int) * (13404002288686559830425299 : Int) = (19061344948269060441 : Int) * 1218545662607869075493209 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G020082P01LogY ^ 2) * q11EdgeS003G020082P01LogH5) = N3.frac (19061344948269060441) (13404002288686559830425299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13404002288686559830425299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (120636020598179038473827691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13404002288686559830425299 + (19061344948269060441 : Int) * 9) * (120636020598179038473827691 : Int) = (13404173840791094251969268 : Int) * 9 * 13404002288686559830425299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082P01LogY ^ 2) * q11EdgeS003G020082P01LogH5)) = N3.frac (13404173840791094251969268) (120636020598179038473827691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (120636020598179038473827691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (120636020598179038473827691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13404173840791094251969268 : Int) * 120636020598179038473827691 = (13404173840791094251969268 : Int) * 120636020598179038473827691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082P01LogY ^ 2) * q11EdgeS003G020082P01LogH5)) = q11EdgeS003G020082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P01LogY ^ 2) 4 1 q11EdgeS003G020082P01LogH5 q11EdgeS003G020082P01LogH4 q11EdgeS003G020082P01LogH5_exact hBridge32
theorem q11EdgeS003G020082P01LogH3_exact : hsum (q11EdgeS003G020082P01LogY ^ 2) 3 3 = q11EdgeS003G020082P01LogH3 := by
  have hBridge1 : q11EdgeS003G020082P01LogY = N3.frac (4365930021) (1103877557797) := rfl
  have hInt2 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4365930021 : Int) * (4365930021 : Int) * (1218545662607869075493209 : Int) = (19061344948269060441 : Int) * 1103877557797 * 1103877557797 := rfl
  have hBridge6 : (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) = N3.frac (19061344948269060441) (1218545662607869075493209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P01LogY ^ 2) = (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) := pow_two q11EdgeS003G020082P01LogY
  have hBridge8 : (q11EdgeS003G020082P01LogY ^ 2) = N3.frac (19061344948269060441) (1218545662607869075493209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P01LogH3 = N3.frac (2333369653416728570303243164433929161627880513345) (16333388850464957638200960365356530847132656294491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P01LogH4 = N3.frac (13404173840791094251969268) (120636020598179038473827691) := rfl
  have hInt19 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (120636020598179038473827691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16333388850464957638200960365356530847132656294491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19061344948269060441 : Int) * (13404173840791094251969268 : Int) * (16333388850464957638200960365356530847132656294491 : Int) = (28389064591764845963112240139040608929614132 : Int) * 1218545662607869075493209 * 120636020598179038473827691 := rfl
  have hBridge23 : ((q11EdgeS003G020082P01LogY ^ 2) * q11EdgeS003G020082P01LogH4) = N3.frac (28389064591764845963112240139040608929614132) (16333388850464957638200960365356530847132656294491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16333388850464957638200960365356530847132656294491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16333388850464957638200960365356530847132656294491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16333388850464957638200960365356530847132656294491 + (28389064591764845963112240139040608929614132 : Int) * 7) * (16333388850464957638200960365356530847132656294491 : Int) = (2333369653416728570303243164433929161627880513345 : Int) * 7 * 16333388850464957638200960365356530847132656294491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082P01LogY ^ 2) * q11EdgeS003G020082P01LogH4)) = N3.frac (2333369653416728570303243164433929161627880513345) (16333388850464957638200960365356530847132656294491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16333388850464957638200960365356530847132656294491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16333388850464957638200960365356530847132656294491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2333369653416728570303243164433929161627880513345 : Int) * 16333388850464957638200960365356530847132656294491 = (2333369653416728570303243164433929161627880513345 : Int) * 16333388850464957638200960365356530847132656294491 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082P01LogY ^ 2) * q11EdgeS003G020082P01LogH4)) = q11EdgeS003G020082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P01LogY ^ 2) 3 2 q11EdgeS003G020082P01LogH4 q11EdgeS003G020082P01LogH3 q11EdgeS003G020082P01LogH4_exact hBridge32
theorem q11EdgeS003G020082P01LogH2_exact : hsum (q11EdgeS003G020082P01LogY ^ 2) 2 4 = q11EdgeS003G020082P01LogH2 := by
  have hBridge1 : q11EdgeS003G020082P01LogY = N3.frac (4365930021) (1103877557797) := rfl
  have hInt2 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4365930021 : Int) * (4365930021 : Int) * (1218545662607869075493209 : Int) = (19061344948269060441 : Int) * 1103877557797 * 1103877557797 := rfl
  have hBridge6 : (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) = N3.frac (19061344948269060441) (1218545662607869075493209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P01LogY ^ 2) = (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) := pow_two q11EdgeS003G020082P01LogY
  have hBridge8 : (q11EdgeS003G020082P01LogY ^ 2) = N3.frac (19061344948269060441) (1218545662607869075493209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P01LogH2 = N3.frac (19903202525241080789684468244980840986818149069802498888251321423735037344) (99514900697109013966233836192177547401615386891408129773253110220873058095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P01LogH3 = N3.frac (2333369653416728570303243164433929161627880513345) (16333388850464957638200960365356530847132656294491) := rfl
  have hInt19 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16333388850464957638200960365356530847132656294491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19902980139421802793246767238435509480323077378281625954650622044174611619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19061344948269060441 : Int) * (2333369653416728570303243164433929161627880513345 : Int) * (19902980139421802793246767238435509480323077378281625954650622044174611619 : Int) = (44477163855599287540201309066301299014338304174586720139875912085145 : Int) * 1218545662607869075493209 * 16333388850464957638200960365356530847132656294491 := rfl
  have hBridge23 : ((q11EdgeS003G020082P01LogY ^ 2) * q11EdgeS003G020082P01LogH3) = N3.frac (44477163855599287540201309066301299014338304174586720139875912085145) (19902980139421802793246767238435509480323077378281625954650622044174611619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19902980139421802793246767238435509480323077378281625954650622044174611619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99514900697109013966233836192177547401615386891408129773253110220873058095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19902980139421802793246767238435509480323077378281625954650622044174611619 + (44477163855599287540201309066301299014338304174586720139875912085145 : Int) * 5) * (99514900697109013966233836192177547401615386891408129773253110220873058095 : Int) = (19903202525241080789684468244980840986818149069802498888251321423735037344 : Int) * 5 * 19902980139421802793246767238435509480323077378281625954650622044174611619 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082P01LogY ^ 2) * q11EdgeS003G020082P01LogH3)) = N3.frac (19903202525241080789684468244980840986818149069802498888251321423735037344) (99514900697109013966233836192177547401615386891408129773253110220873058095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99514900697109013966233836192177547401615386891408129773253110220873058095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99514900697109013966233836192177547401615386891408129773253110220873058095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19903202525241080789684468244980840986818149069802498888251321423735037344 : Int) * 99514900697109013966233836192177547401615386891408129773253110220873058095 = (19903202525241080789684468244980840986818149069802498888251321423735037344 : Int) * 99514900697109013966233836192177547401615386891408129773253110220873058095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082P01LogY ^ 2) * q11EdgeS003G020082P01LogH3)) = q11EdgeS003G020082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P01LogY ^ 2) 2 3 q11EdgeS003G020082P01LogH3 q11EdgeS003G020082P01LogH2 q11EdgeS003G020082P01LogH3_exact hBridge32
theorem q11EdgeS003G020082P01LogH1_exact : hsum (q11EdgeS003G020082P01LogY ^ 2) 1 5 = q11EdgeS003G020082P01LogH1 := by
  have hBridge1 : q11EdgeS003G020082P01LogY = N3.frac (4365930021) (1103877557797) := rfl
  have hInt2 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4365930021 : Int) * (4365930021 : Int) * (1218545662607869075493209 : Int) = (19061344948269060441 : Int) * 1103877557797 * 1103877557797 := rfl
  have hBridge6 : (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) = N3.frac (19061344948269060441) (1218545662607869075493209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P01LogY ^ 2) = (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) := pow_two q11EdgeS003G020082P01LogY
  have hBridge8 : (q11EdgeS003G020082P01LogY ^ 2) = N3.frac (19061344948269060441) (1218545662607869075493209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P01LogH1 = N3.frac (121264588754741722234448535518038003992483446745777772883365080342951492155302664891460873019302967) (363790351827944986782605435164000894887451540734820008955743989201173700767523335936666476704930565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P01LogH2 = N3.frac (19903202525241080789684468244980840986818149069802498888251321423735037344) (99514900697109013966233836192177547401615386891408129773253110220873058095) := rfl
  have hInt19 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99514900697109013966233836192177547401615386891408129773253110220873058095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (121263450609314995594201811721333631629150513578273336318581329733724566922507778645555492234976855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19061344948269060441 : Int) * (19903202525241080789684468244980840986818149069802498888251321423735037344 : Int) * (121263450609314995594201811721333631629150513578273336318581329733724566922507778645555492234976855 : Int) = (379381808908880082241265568124121110977722501478854927916869742308410931628748635126928108704 : Int) * 1218545662607869075493209 * 99514900697109013966233836192177547401615386891408129773253110220873058095 := rfl
  have hBridge23 : ((q11EdgeS003G020082P01LogY ^ 2) * q11EdgeS003G020082P01LogH2) = N3.frac (379381808908880082241265568124121110977722501478854927916869742308410931628748635126928108704) (121263450609314995594201811721333631629150513578273336318581329733724566922507778645555492234976855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (121263450609314995594201811721333631629150513578273336318581329733724566922507778645555492234976855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (363790351827944986782605435164000894887451540734820008955743989201173700767523335936666476704930565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 121263450609314995594201811721333631629150513578273336318581329733724566922507778645555492234976855 + (379381808908880082241265568124121110977722501478854927916869742308410931628748635126928108704 : Int) * 3) * (363790351827944986782605435164000894887451540734820008955743989201173700767523335936666476704930565 : Int) = (121264588754741722234448535518038003992483446745777772883365080342951492155302664891460873019302967 : Int) * 3 * 121263450609314995594201811721333631629150513578273336318581329733724566922507778645555492234976855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082P01LogY ^ 2) * q11EdgeS003G020082P01LogH2)) = N3.frac (121264588754741722234448535518038003992483446745777772883365080342951492155302664891460873019302967) (363790351827944986782605435164000894887451540734820008955743989201173700767523335936666476704930565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363790351827944986782605435164000894887451540734820008955743989201173700767523335936666476704930565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363790351827944986782605435164000894887451540734820008955743989201173700767523335936666476704930565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (121264588754741722234448535518038003992483446745777772883365080342951492155302664891460873019302967 : Int) * 363790351827944986782605435164000894887451540734820008955743989201173700767523335936666476704930565 = (121264588754741722234448535518038003992483446745777772883365080342951492155302664891460873019302967 : Int) * 363790351827944986782605435164000894887451540734820008955743989201173700767523335936666476704930565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082P01LogY ^ 2) * q11EdgeS003G020082P01LogH2)) = q11EdgeS003G020082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P01LogY ^ 2) 1 4 q11EdgeS003G020082P01LogH2 q11EdgeS003G020082P01LogH1 q11EdgeS003G020082P01LogH2_exact hBridge32
theorem q11EdgeS003G020082P01LogH0_exact : hsum (q11EdgeS003G020082P01LogY ^ 2) 0 6 = q11EdgeS003G020082P01LogH0 := by
  have hBridge1 : q11EdgeS003G020082P01LogY = N3.frac (4365930021) (1103877557797) := rfl
  have hInt2 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4365930021 : Int) * (4365930021 : Int) * (1218545662607869075493209 : Int) = (19061344948269060441 : Int) * 1103877557797 * 1103877557797 := rfl
  have hBridge6 : (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) = N3.frac (19061344948269060441) (1218545662607869075493209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P01LogY ^ 2) = (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) := pow_two q11EdgeS003G020082P01LogY
  have hBridge8 : (q11EdgeS003G020082P01LogY ^ 2) = N3.frac (19061344948269060441) (1218545662607869075493209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P01LogH0 = N3.frac (147765822261563100992945076812388916076965475653162246346572093918238203185638366558079694222219363698625897491437762553844) (147765051772844346285864447992618019992799264847946776268055978037788238276110871686398840656067440254693852264979824677695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P01LogH1 = N3.frac (121264588754741722234448535518038003992483446745777772883365080342951492155302664891460873019302967) (363790351827944986782605435164000894887451540734820008955743989201173700767523335936666476704930565) := rfl
  have hInt19 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (363790351827944986782605435164000894887451540734820008955743989201173700767523335936666476704930565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147765051772844346285864447992618019992799264847946776268055978037788238276110871686398840656067440254693852264979824677695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19061344948269060441 : Int) * (121264588754741722234448535518038003992483446745777772883365080342951492155302664891460873019302967 : Int) * (147765051772844346285864447992618019992799264847946776268055978037788238276110871686398840656067440254693852264979824677695 : Int) = (770488718754707080628819770896084166210805215470078516115880449964909527494871680853566151923443932045226457937876149 : Int) * 1218545662607869075493209 * 363790351827944986782605435164000894887451540734820008955743989201173700767523335936666476704930565 := rfl
  have hBridge23 : ((q11EdgeS003G020082P01LogY ^ 2) * q11EdgeS003G020082P01LogH1) = N3.frac (770488718754707080628819770896084166210805215470078516115880449964909527494871680853566151923443932045226457937876149) (147765051772844346285864447992618019992799264847946776268055978037788238276110871686398840656067440254693852264979824677695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147765051772844346285864447992618019992799264847946776268055978037788238276110871686398840656067440254693852264979824677695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (147765051772844346285864447992618019992799264847946776268055978037788238276110871686398840656067440254693852264979824677695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 147765051772844346285864447992618019992799264847946776268055978037788238276110871686398840656067440254693852264979824677695 + (770488718754707080628819770896084166210805215470078516115880449964909527494871680853566151923443932045226457937876149 : Int) * 1) * (147765051772844346285864447992618019992799264847946776268055978037788238276110871686398840656067440254693852264979824677695 : Int) = (147765822261563100992945076812388916076965475653162246346572093918238203185638366558079694222219363698625897491437762553844 : Int) * 1 * 147765051772844346285864447992618019992799264847946776268055978037788238276110871686398840656067440254693852264979824677695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082P01LogY ^ 2) * q11EdgeS003G020082P01LogH1)) = N3.frac (147765822261563100992945076812388916076965475653162246346572093918238203185638366558079694222219363698625897491437762553844) (147765051772844346285864447992618019992799264847946776268055978037788238276110871686398840656067440254693852264979824677695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (147765051772844346285864447992618019992799264847946776268055978037788238276110871686398840656067440254693852264979824677695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (147765051772844346285864447992618019992799264847946776268055978037788238276110871686398840656067440254693852264979824677695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (147765822261563100992945076812388916076965475653162246346572093918238203185638366558079694222219363698625897491437762553844 : Int) * 147765051772844346285864447992618019992799264847946776268055978037788238276110871686398840656067440254693852264979824677695 = (147765822261563100992945076812388916076965475653162246346572093918238203185638366558079694222219363698625897491437762553844 : Int) * 147765051772844346285864447992618019992799264847946776268055978037788238276110871686398840656067440254693852264979824677695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082P01LogY ^ 2) * q11EdgeS003G020082P01LogH1)) = q11EdgeS003G020082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P01LogY ^ 2) 0 5 q11EdgeS003G020082P01LogH1 q11EdgeS003G020082P01LogH0 q11EdgeS003G020082P01LogH1_exact hBridge32
theorem q11EdgeS003G020082P01LogP0_exact : (q11EdgeS003G020082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G020082P01LogP0 := by
  have hBridge1 : q11EdgeS003G020082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G020082P01LogP1_exact : (q11EdgeS003G020082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G020082P01LogP1 := by
  have hBridge1 : q11EdgeS003G020082P01LogP1 = N3.frac (19061344948269060441) (1218545662607869075493209) := rfl
  have hBridge2 : q11EdgeS003G020082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082P01LogY = N3.frac (4365930021) (1103877557797) := rfl
  have hInt4 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4365930021 : Int) * (4365930021 : Int) * (1218545662607869075493209 : Int) = (19061344948269060441 : Int) * 1103877557797 * 1103877557797 := rfl
  have hBridge8 : (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) = N3.frac (19061344948269060441) (1218545662607869075493209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P01LogY ^ 2) = (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) := pow_two q11EdgeS003G020082P01LogY
  have hBridge10 : (q11EdgeS003G020082P01LogY ^ 2) = N3.frac (19061344948269060441) (1218545662607869075493209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19061344948269060441 : Int) * (1218545662607869075493209 : Int) = (19061344948269060441 : Int) * 1 * 1218545662607869075493209 := rfl
  have hBridge15 : (q11EdgeS003G020082P01LogP0 * (q11EdgeS003G020082P01LogY ^ 2)) = N3.frac (19061344948269060441) (1218545662607869075493209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19061344948269060441 : Int) * 1218545662607869075493209 = (19061344948269060441 : Int) * 1218545662607869075493209 := rfl
  have hBridge19 : (q11EdgeS003G020082P01LogP0 * (q11EdgeS003G020082P01LogY ^ 2)) = q11EdgeS003G020082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P01LogY ^ 2) 0 q11EdgeS003G020082P01LogP0 q11EdgeS003G020082P01LogP1 q11EdgeS003G020082P01LogP0_exact hBridge19
theorem q11EdgeS003G020082P01LogP2_exact : (q11EdgeS003G020082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G020082P01LogP2 := by
  have hBridge1 : q11EdgeS003G020082P01LogP2 = N3.frac (363334871236902430459596397656911114481) (1484853531860450694381905487759684622466605117681) := rfl
  have hBridge2 : q11EdgeS003G020082P01LogP1 = N3.frac (19061344948269060441) (1218545662607869075493209) := rfl
  have hBridge3 : q11EdgeS003G020082P01LogY = N3.frac (4365930021) (1103877557797) := rfl
  have hInt4 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4365930021 : Int) * (4365930021 : Int) * (1218545662607869075493209 : Int) = (19061344948269060441 : Int) * 1103877557797 * 1103877557797 := rfl
  have hBridge8 : (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) = N3.frac (19061344948269060441) (1218545662607869075493209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P01LogY ^ 2) = (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) := pow_two q11EdgeS003G020082P01LogY
  have hBridge10 : (q11EdgeS003G020082P01LogY ^ 2) = N3.frac (19061344948269060441) (1218545662607869075493209) := hBridge9.trans hBridge8
  have hInt11 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1484853531860450694381905487759684622466605117681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19061344948269060441 : Int) * (19061344948269060441 : Int) * (1484853531860450694381905487759684622466605117681 : Int) = (363334871236902430459596397656911114481 : Int) * 1218545662607869075493209 * 1218545662607869075493209 := rfl
  have hBridge15 : (q11EdgeS003G020082P01LogP1 * (q11EdgeS003G020082P01LogY ^ 2)) = N3.frac (363334871236902430459596397656911114481) (1484853531860450694381905487759684622466605117681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1484853531860450694381905487759684622466605117681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1484853531860450694381905487759684622466605117681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (363334871236902430459596397656911114481 : Int) * 1484853531860450694381905487759684622466605117681 = (363334871236902430459596397656911114481 : Int) * 1484853531860450694381905487759684622466605117681 := rfl
  have hBridge19 : (q11EdgeS003G020082P01LogP1 * (q11EdgeS003G020082P01LogY ^ 2)) = q11EdgeS003G020082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P01LogY ^ 2) 1 q11EdgeS003G020082P01LogP1 q11EdgeS003G020082P01LogP2 q11EdgeS003G020082P01LogP1_exact hBridge19
theorem q11EdgeS003G020082P01LogP3_exact : (q11EdgeS003G020082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G020082P01LogP3 := by
  have hBridge1 : q11EdgeS003G020082P01LogP3 = N3.frac (6925651312381519694695628296009992548733038863148059346121) (1809361830856527526658797021675955407302097943480147814059147458561328329) := rfl
  have hBridge2 : q11EdgeS003G020082P01LogP2 = N3.frac (363334871236902430459596397656911114481) (1484853531860450694381905487759684622466605117681) := rfl
  have hBridge3 : q11EdgeS003G020082P01LogY = N3.frac (4365930021) (1103877557797) := rfl
  have hInt4 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4365930021 : Int) * (4365930021 : Int) * (1218545662607869075493209 : Int) = (19061344948269060441 : Int) * 1103877557797 * 1103877557797 := rfl
  have hBridge8 : (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) = N3.frac (19061344948269060441) (1218545662607869075493209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P01LogY ^ 2) = (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) := pow_two q11EdgeS003G020082P01LogY
  have hBridge10 : (q11EdgeS003G020082P01LogY ^ 2) = N3.frac (19061344948269060441) (1218545662607869075493209) := hBridge9.trans hBridge8
  have hInt11 : (1484853531860450694381905487759684622466605117681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1809361830856527526658797021675955407302097943480147814059147458561328329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (363334871236902430459596397656911114481 : Int) * (19061344948269060441 : Int) * (1809361830856527526658797021675955407302097943480147814059147458561328329 : Int) = (6925651312381519694695628296009992548733038863148059346121 : Int) * 1484853531860450694381905487759684622466605117681 * 1218545662607869075493209 := rfl
  have hBridge15 : (q11EdgeS003G020082P01LogP2 * (q11EdgeS003G020082P01LogY ^ 2)) = N3.frac (6925651312381519694695628296009992548733038863148059346121) (1809361830856527526658797021675955407302097943480147814059147458561328329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1809361830856527526658797021675955407302097943480147814059147458561328329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1809361830856527526658797021675955407302097943480147814059147458561328329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6925651312381519694695628296009992548733038863148059346121 : Int) * 1809361830856527526658797021675955407302097943480147814059147458561328329 = (6925651312381519694695628296009992548733038863148059346121 : Int) * 1809361830856527526658797021675955407302097943480147814059147458561328329 := rfl
  have hBridge19 : (q11EdgeS003G020082P01LogP2 * (q11EdgeS003G020082P01LogY ^ 2)) = q11EdgeS003G020082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P01LogY ^ 2) 2 q11EdgeS003G020082P01LogP2 q11EdgeS003G020082P01LogP3 q11EdgeS003G020082P01LogP2_exact hBridge19
theorem q11EdgeS003G020082P01LogP4_exact : (q11EdgeS003G020082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G020082P01LogP4 := by
  have hBridge1 : q11EdgeS003G020082P01LogP4 = N3.frac (132012228656736469077370617267140911136406681270323749820976462242669487899361) (2204790011078454465349123849478793302348191155968606114883296904249537580409232339010099858817761) := rfl
  have hBridge2 : q11EdgeS003G020082P01LogP3 = N3.frac (6925651312381519694695628296009992548733038863148059346121) (1809361830856527526658797021675955407302097943480147814059147458561328329) := rfl
  have hBridge3 : q11EdgeS003G020082P01LogY = N3.frac (4365930021) (1103877557797) := rfl
  have hInt4 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4365930021 : Int) * (4365930021 : Int) * (1218545662607869075493209 : Int) = (19061344948269060441 : Int) * 1103877557797 * 1103877557797 := rfl
  have hBridge8 : (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) = N3.frac (19061344948269060441) (1218545662607869075493209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P01LogY ^ 2) = (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) := pow_two q11EdgeS003G020082P01LogY
  have hBridge10 : (q11EdgeS003G020082P01LogY ^ 2) = N3.frac (19061344948269060441) (1218545662607869075493209) := hBridge9.trans hBridge8
  have hInt11 : (1809361830856527526658797021675955407302097943480147814059147458561328329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2204790011078454465349123849478793302348191155968606114883296904249537580409232339010099858817761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6925651312381519694695628296009992548733038863148059346121 : Int) * (19061344948269060441 : Int) * (2204790011078454465349123849478793302348191155968606114883296904249537580409232339010099858817761 : Int) = (132012228656736469077370617267140911136406681270323749820976462242669487899361 : Int) * 1809361830856527526658797021675955407302097943480147814059147458561328329 * 1218545662607869075493209 := rfl
  have hBridge15 : (q11EdgeS003G020082P01LogP3 * (q11EdgeS003G020082P01LogY ^ 2)) = N3.frac (132012228656736469077370617267140911136406681270323749820976462242669487899361) (2204790011078454465349123849478793302348191155968606114883296904249537580409232339010099858817761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2204790011078454465349123849478793302348191155968606114883296904249537580409232339010099858817761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2204790011078454465349123849478793302348191155968606114883296904249537580409232339010099858817761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132012228656736469077370617267140911136406681270323749820976462242669487899361 : Int) * 2204790011078454465349123849478793302348191155968606114883296904249537580409232339010099858817761 = (132012228656736469077370617267140911136406681270323749820976462242669487899361 : Int) * 2204790011078454465349123849478793302348191155968606114883296904249537580409232339010099858817761 := rfl
  have hBridge19 : (q11EdgeS003G020082P01LogP3 * (q11EdgeS003G020082P01LogY ^ 2)) = q11EdgeS003G020082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P01LogY ^ 2) 3 q11EdgeS003G020082P01LogP3 q11EdgeS003G020082P01LogP4 q11EdgeS003G020082P01LogP3_exact hBridge19
theorem q11EdgeS003G020082P01LogP5_exact : (q11EdgeS003G020082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G020082P01LogP5 := by
  have hBridge1 : q11EdgeS003G020082P01LogP5 = N3.frac (2516330627815823789475070988559398174296401581265035223792425341335826391185864431209674234278201) (2686637304960806296106626327138509454414532088144486841237381418868877059565652212479978921019408004630797313908724085049) := rfl
  have hBridge2 : q11EdgeS003G020082P01LogP4 = N3.frac (132012228656736469077370617267140911136406681270323749820976462242669487899361) (2204790011078454465349123849478793302348191155968606114883296904249537580409232339010099858817761) := rfl
  have hBridge3 : q11EdgeS003G020082P01LogY = N3.frac (4365930021) (1103877557797) := rfl
  have hInt4 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4365930021 : Int) * (4365930021 : Int) * (1218545662607869075493209 : Int) = (19061344948269060441 : Int) * 1103877557797 * 1103877557797 := rfl
  have hBridge8 : (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) = N3.frac (19061344948269060441) (1218545662607869075493209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P01LogY ^ 2) = (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) := pow_two q11EdgeS003G020082P01LogY
  have hBridge10 : (q11EdgeS003G020082P01LogY ^ 2) = N3.frac (19061344948269060441) (1218545662607869075493209) := hBridge9.trans hBridge8
  have hInt11 : (2204790011078454465349123849478793302348191155968606114883296904249537580409232339010099858817761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2686637304960806296106626327138509454414532088144486841237381418868877059565652212479978921019408004630797313908724085049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132012228656736469077370617267140911136406681270323749820976462242669487899361 : Int) * (19061344948269060441 : Int) * (2686637304960806296106626327138509454414532088144486841237381418868877059565652212479978921019408004630797313908724085049 : Int) = (2516330627815823789475070988559398174296401581265035223792425341335826391185864431209674234278201 : Int) * 2204790011078454465349123849478793302348191155968606114883296904249537580409232339010099858817761 * 1218545662607869075493209 := rfl
  have hBridge15 : (q11EdgeS003G020082P01LogP4 * (q11EdgeS003G020082P01LogY ^ 2)) = N3.frac (2516330627815823789475070988559398174296401581265035223792425341335826391185864431209674234278201) (2686637304960806296106626327138509454414532088144486841237381418868877059565652212479978921019408004630797313908724085049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2686637304960806296106626327138509454414532088144486841237381418868877059565652212479978921019408004630797313908724085049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2686637304960806296106626327138509454414532088144486841237381418868877059565652212479978921019408004630797313908724085049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2516330627815823789475070988559398174296401581265035223792425341335826391185864431209674234278201 : Int) * 2686637304960806296106626327138509454414532088144486841237381418868877059565652212479978921019408004630797313908724085049 = (2516330627815823789475070988559398174296401581265035223792425341335826391185864431209674234278201 : Int) * 2686637304960806296106626327138509454414532088144486841237381418868877059565652212479978921019408004630797313908724085049 := rfl
  have hBridge19 : (q11EdgeS003G020082P01LogP4 * (q11EdgeS003G020082P01LogY ^ 2)) = q11EdgeS003G020082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P01LogY ^ 2) 4 q11EdgeS003G020082P01LogP4 q11EdgeS003G020082P01LogP5 q11EdgeS003G020082P01LogP4_exact hBridge19
theorem q11EdgeS003G020082P01LogP6_exact : (q11EdgeS003G020082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G020082P01LogP6 := by
  have hBridge1 : q11EdgeS003G020082P01LogP6 = N3.frac (47964646100691866092390792375292503946233235363096275286246063895932953607835141682763324691112044170819778077746641) (3273790234960485326895108933400548928167601028883639466086438479396368196734900604423973473902864246655537502944307680065509663842564856937932241) := rfl
  have hBridge2 : q11EdgeS003G020082P01LogP5 = N3.frac (2516330627815823789475070988559398174296401581265035223792425341335826391185864431209674234278201) (2686637304960806296106626327138509454414532088144486841237381418868877059565652212479978921019408004630797313908724085049) := rfl
  have hBridge3 : q11EdgeS003G020082P01LogY = N3.frac (4365930021) (1103877557797) := rfl
  have hInt4 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4365930021 : Int) * (4365930021 : Int) * (1218545662607869075493209 : Int) = (19061344948269060441 : Int) * 1103877557797 * 1103877557797 := rfl
  have hBridge8 : (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) = N3.frac (19061344948269060441) (1218545662607869075493209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P01LogY ^ 2) = (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) := pow_two q11EdgeS003G020082P01LogY
  have hBridge10 : (q11EdgeS003G020082P01LogY ^ 2) = N3.frac (19061344948269060441) (1218545662607869075493209) := hBridge9.trans hBridge8
  have hInt11 : (2686637304960806296106626327138509454414532088144486841237381418868877059565652212479978921019408004630797313908724085049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3273790234960485326895108933400548928167601028883639466086438479396368196734900604423973473902864246655537502944307680065509663842564856937932241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2516330627815823789475070988559398174296401581265035223792425341335826391185864431209674234278201 : Int) * (19061344948269060441 : Int) * (3273790234960485326895108933400548928167601028883639466086438479396368196734900604423973473902864246655537502944307680065509663842564856937932241 : Int) = (47964646100691866092390792375292503946233235363096275286246063895932953607835141682763324691112044170819778077746641 : Int) * 2686637304960806296106626327138509454414532088144486841237381418868877059565652212479978921019408004630797313908724085049 * 1218545662607869075493209 := rfl
  have hBridge15 : (q11EdgeS003G020082P01LogP5 * (q11EdgeS003G020082P01LogY ^ 2)) = N3.frac (47964646100691866092390792375292503946233235363096275286246063895932953607835141682763324691112044170819778077746641) (3273790234960485326895108933400548928167601028883639466086438479396368196734900604423973473902864246655537502944307680065509663842564856937932241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3273790234960485326895108933400548928167601028883639466086438479396368196734900604423973473902864246655537502944307680065509663842564856937932241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3273790234960485326895108933400548928167601028883639466086438479396368196734900604423973473902864246655537502944307680065509663842564856937932241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47964646100691866092390792375292503946233235363096275286246063895932953607835141682763324691112044170819778077746641 : Int) * 3273790234960485326895108933400548928167601028883639466086438479396368196734900604423973473902864246655537502944307680065509663842564856937932241 = (47964646100691866092390792375292503946233235363096275286246063895932953607835141682763324691112044170819778077746641 : Int) * 3273790234960485326895108933400548928167601028883639466086438479396368196734900604423973473902864246655537502944307680065509663842564856937932241 := rfl
  have hBridge19 : (q11EdgeS003G020082P01LogP5 * (q11EdgeS003G020082P01LogY ^ 2)) = q11EdgeS003G020082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P01LogY ^ 2) 5 q11EdgeS003G020082P01LogP5 q11EdgeS003G020082P01LogP6 q11EdgeS003G020082P01LogP5_exact hBridge19
def q11EdgeS003G020082P01LogPositive : QI := ⟨((1532944139711 : Rat) / 1099511627776), ((1532944139713 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G020082P01LogPositive_exact : logPos q11EdgeS003G020082P01LogArgument q11EdgeS003G020082P01LogK = q11EdgeS003G020082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G020082P01LogArgument q11EdgeS003G020082P01LogK q11EdgeS003G020082P01LogDown q11EdgeS003G020082P01LogUp q11EdgeS003G020082P01LogY q11EdgeS003G020082P01LogH0 q11EdgeS003G020082P01LogP6 q11EdgeS003G020082P01LogPositive
    q11EdgeS003G020082P01LogDown_exact q11EdgeS003G020082P01LogUp_exact q11EdgeS003G020082P01LogY_exact q11EdgeS003G020082P01LogH0_exact q11EdgeS003G020082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P01LogDown = N3.frac (554121743909) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G020082P01LogUp = N3.frac (1108243487819) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G020082P01LogY = N3.frac (4365930021) (1103877557797) := rfl
  have hBridge7 : q11EdgeS003G020082P01LogH0 = N3.frac (147765822261563100992945076812388916076965475653162246346572093918238203185638366558079694222219363698625897491437762553844) (147765051772844346285864447992618019992799264847946776268055978037788238276110871686398840656067440254693852264979824677695) := rfl
  have hBridge8 : q11EdgeS003G020082P01LogP6 = N3.frac (47964646100691866092390792375292503946233235363096275286246063895932953607835141682763324691112044170819778077746641) (3273790234960485326895108933400548928167601028883639466086438479396368196734900604423973473902864246655537502944307680065509663842564856937932241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (554121743909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 554121743908 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G020082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1103877557797 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1103877557796 rfl
  have hInt15 : (0 : Int) * 1103877557797 ≤ (4365930021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4365930021 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G020082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (147765051772844346285864447992618019992799264847946776268055978037788238276110871686398840656067440254693852264979824677695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (163114524478754682182259014473078698993944972006008477936620790861239948647684386404382787085111879178480657304175845774691189259237915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4365930021 : Int) * (147765822261563100992945076812388916076965475653162246346572093918238203185638366558079694222219363698625897491437762553844 : Int) * (163114524478754682182259014473078698993944972006008477936620790861239948647684386404382787085111879178480657304175845774691189259237915 : Int) = (645135239489508457010953820059359753428073116734685634908296675278467690717276380605322577115287765219348402305936717986897148550724 : Int) * 1103877557797 * 147765051772844346285864447992618019992799264847946776268055978037788238276110871686398840656067440254693852264979824677695 := rfl
  have hBridge21 : (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogH0) = N3.frac (645135239489508457010953820059359753428073116734685634908296675278467690717276380605322577115287765219348402305936717986897148550724) (163114524478754682182259014473078698993944972006008477936620790861239948647684386404382787085111879178480657304175845774691189259237915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (163114524478754682182259014473078698993944972006008477936620790861239948647684386404382787085111879178480657304175845774691189259237915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (163114524478754682182259014473078698993944972006008477936620790861239948647684386404382787085111879178480657304175845774691189259237915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (645135239489508457010953820059359753428073116734685634908296675278467690717276380605322577115287765219348402305936717986897148550724 : Int) * (163114524478754682182259014473078698993944972006008477936620790861239948647684386404382787085111879178480657304175845774691189259237915 : Int) = (1290270478979016914021907640118719506856146233469371269816593350556935381434552761210645154230575530438696804611873435973794297101448 : Int) * 1 * 163114524478754682182259014473078698993944972006008477936620790861239948647684386404382787085111879178480657304175845774691189259237915 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogH0)) = N3.frac (1290270478979016914021907640118719506856146233469371269816593350556935381434552761210645154230575530438696804611873435973794297101448) (163114524478754682182259014473078698993944972006008477936620790861239948647684386404382787085111879178480657304175845774691189259237915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3273790234960485326895108933400548928167601028883639466086438479396368196734900604423973473902864246655537502944307680065509663842564856937932241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3613863569307847351450826050186475473204857406064336391112542713937749227763122908647075012330603898601342963856506058773665628694632928973223333806147233077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4365930021 : Int) * (47964646100691866092390792375292503946233235363096275286246063895932953607835141682763324691112044170819778077746641 : Int) * (3613863569307847351450826050186475473204857406064336391112542713937749227763122908647075012330603898601342963856506058773665628694632928973223333806147233077 : Int) = (209410288357651207043280920095267441635120652139700863785502058756337901959647705891564857506696625520060121290191731973809461 : Int) * 1103877557797 * 3273790234960485326895108933400548928167601028883639466086438479396368196734900604423973473902864246655537502944307680065509663842564856937932241 := rfl
  have hBridge31 : (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogP6) = N3.frac (209410288357651207043280920095267441635120652139700863785502058756337901959647705891564857506696625520060121290191731973809461) (3613863569307847351450826050186475473204857406064336391112542713937749227763122908647075012330603898601342963856506058773665628694632928973223333806147233077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1103877557797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4365930021 : Int) * (4365930021 : Int) * (1218545662607869075493209 : Int) = (19061344948269060441 : Int) * 1103877557797 * 1103877557797 := rfl
  have hBridge36 : (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) = N3.frac (19061344948269060441) (1218545662607869075493209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G020082P01LogY ^ 2) = (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogY) := pow_two q11EdgeS003G020082P01LogY
  have hBridge38 : (q11EdgeS003G020082P01LogY ^ 2) = N3.frac (19061344948269060441) (1218545662607869075493209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1218545662607869075493209 - (19061344948269060441 : Int) * 1) * (1218545662607869075493209 : Int) = (1218526601262920806432768 : Int) * 1 * 1218545662607869075493209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G020082P01LogY ^ 2)) = N3.frac (1218526601262920806432768) (1218545662607869075493209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3613863569307847351450826050186475473204857406064336391112542713937749227763122908647075012330603898601342963856506058773665628694632928973223333806147233077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1218545662607869075493209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3613807038722080761986090851868099606823150406107752468417687076747352900006319086607055419148089394335866246620612117459474260176981067647924493652752072704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1218526601262920806432768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (209410288357651207043280920095267441635120652139700863785502058756337901959647705891564857506696625520060121290191731973809461 : Int) * 1218545662607869075493209 * (3613807038722080761986090851868099606823150406107752468417687076747352900006319086607055419148089394335866246620612117459474260176981067647924493652752072704 : Int) = (209410288357651207043280920095267441635120652139700863785502058756337901959647705891564857506696625520060121290191731973809461 : Int) * 3613863569307847351450826050186475473204857406064336391112542713937749227763122908647075012330603898601342963856506058773665628694632928973223333806147233077 * (1218526601262920806432768 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogP6) / ((1 : Rat) - (q11EdgeS003G020082P01LogY ^ 2))) = N3.frac (209410288357651207043280920095267441635120652139700863785502058756337901959647705891564857506696625520060121290191731973809461) (3613807038722080761986090851868099606823150406107752468417687076747352900006319086607055419148089394335866246620612117459474260176981067647924493652752072704) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3613807038722080761986090851868099606823150406107752468417687076747352900006319086607055419148089394335866246620612117459474260176981067647924493652752072704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1806903519361040380993045425934049803411575203053876234208843538373676450003159543303527709574044697167933123310306058729737130088490533823962246826376036352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (209410288357651207043280920095267441635120652139700863785502058756337901959647705891564857506696625520060121290191731973809461 : Int) * (1806903519361040380993045425934049803411575203053876234208843538373676450003159543303527709574044697167933123310306058729737130088490533823962246826376036352 : Int) = (209410288357651207043280920095267441635120652139700863785502058756337901959647705891564857506696625520060121290191731973809461 : Int) * 1 * 3613807038722080761986090851868099606823150406107752468417687076747352900006319086607055419148089394335866246620612117459474260176981067647924493652752072704 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogP6) / ((1 : Rat) - (q11EdgeS003G020082P01LogY ^ 2)))) = N3.frac (209410288357651207043280920095267441635120652139700863785502058756337901959647705891564857506696625520060121290191731973809461) (1806903519361040380993045425934049803411575203053876234208843538373676450003159543303527709574044697167933123310306058729737130088490533823962246826376036352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G020082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G020082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G020082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G020082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1108243487819 : Int) * 549755813888 - (554121743909 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G020082P01LogUp - q11EdgeS003G020082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1108243487818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (554121743909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1108243487818 : Int) = (1 : Int) * 1099511627776 * (554121743909 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G020082P01LogUp - q11EdgeS003G020082P01LogDown) / q11EdgeS003G020082P01LogDown) = N3.frac (1) (1108243487818) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (163114524478754682182259014473078698993944972006008477936620790861239948647684386404382787085111879178480657304175845774691189259237915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1806903519361040380993045425934049803411575203053876234208843538373676450003159543303527709574044697167933123310306058729737130088490533823962246826376036352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (99379693564857220954617498426372739187636636167963192881486394610552204750173774881694024026572458344236321782066833230135542154866979360317923575450681999360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1290270478979016914021907640118719506856146233469371269816593350556935381434552761210645154230575530438696804611873435973794297101448 : Int) * 1806903519361040380993045425934049803411575203053876234208843538373676450003159543303527709574044697167933123310306058729737130088490533823962246826376036352 - (209410288357651207043280920095267441635120652139700863785502058756337901959647705891564857506696625520060121290191731973809461 : Int) * 163114524478754682182259014473078698993944972006008477936620790861239948647684386404382787085111879178480657304175845774691189259237915) * (99379693564857220954617498426372739187636636167963192881486394610552204750173774881694024026572458344236321782066833230135542154866979360317923575450681999360 : Int) = (786114450730091192707090657497911617843739513541531503553469967006487858589687227783640358859101845628790859479036268234337140403747802443975045888984203677 : Int) * 163114524478754682182259014473078698993944972006008477936620790861239948647684386404382787085111879178480657304175845774691189259237915 * 1806903519361040380993045425934049803411575203053876234208843538373676450003159543303527709574044697167933123310306058729737130088490533823962246826376036352 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogP6) / ((1 : Rat) - (q11EdgeS003G020082P01LogY ^ 2))))) = N3.frac (786114450730091192707090657497911617843739513541531503553469967006487858589687227783640358859101845628790859479036268234337140403747802443975045888984203677) (99379693564857220954617498426372739187636636167963192881486394610552204750173774881694024026572458344236321782066833230135542154866979360317923575450681999360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G020082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (99379693564857220954617498426372739187636636167963192881486394610552204750173774881694024026572458344236321782066833230135542154866979360317923575450681999360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (9477586132512781234227895586621545714152968994900054252766265355162830805795075882119562533051725229667312792021449397100023475157449661285202367348736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((786114450730091192707090657497911617843739513541531503553469967006487858589687227783640358859101845628790859479036268234337140403747802443975045888984203677 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 99379693564857220954617498426372739187636636167963192881486394610552204750173774881694024026572458344236321782066833230135542154866979360317923575450681999360) * (9477586132512781234227895586621545714152968994900054252766265355162830805795075882119562533051725229667312792021449397100023475157449661285202367348736000000000000000000000 : Int) = (13213693928672250493359411752033937240017984203085994091302930228589220797680247437507716773404990833753246029679387828435001451004148033275718277571300889342944504195271949 : Int) * 99379693564857220954617498426372739187636636167963192881486394610552204750173774881694024026572458344236321782066833230135542154866979360317923575450681999360 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogP6) / ((1 : Rat) - (q11EdgeS003G020082P01LogY ^ 2))))) + ((q11EdgeS003G020082P01LogK : Rat) * L2.lo)) = N3.frac (13213693928672250493359411752033937240017984203085994091302930228589220797680247437507716773404990833753246029679387828435001451004148033275718277571300889342944504195271949) (9477586132512781234227895586621545714152968994900054252766265355162830805795075882119562533051725229667312792021449397100023475157449661285202367348736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (163114524478754682182259014473078698993944972006008477936620790861239948647684386404382787085111879178480657304175845774691189259237915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1806903519361040380993045425934049803411575203053876234208843538373676450003159543303527709574044697167933123310306058729737130088490533823962246826376036352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (99379693564857220954617498426372739187636636167963192881486394610552204750173774881694024026572458344236321782066833230135542154866979360317923575450681999360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1290270478979016914021907640118719506856146233469371269816593350556935381434552761210645154230575530438696804611873435973794297101448 : Int) * 1806903519361040380993045425934049803411575203053876234208843538373676450003159543303527709574044697167933123310306058729737130088490533823962246826376036352 + (209410288357651207043280920095267441635120652139700863785502058756337901959647705891564857506696625520060121290191731973809461 : Int) * 163114524478754682182259014473078698993944972006008477936620790861239948647684386404382787085111879178480657304175845774691189259237915) * (99379693564857220954617498426372739187636636167963192881486394610552204750173774881694024026572458344236321782066833230135542154866979360317923575450681999360 : Int) = (786114450730091192707090657520946749563081146316292404763949385586351130325054322800045585322299014844352107127108402560073769210954415785896136406103244387 : Int) * 163114524478754682182259014473078698993944972006008477936620790861239948647684386404382787085111879178480657304175845774691189259237915 * 1806903519361040380993045425934049803411575203053876234208843538373676450003159543303527709574044697167933123310306058729737130088490533823962246826376036352 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogP6) / ((1 : Rat) - (q11EdgeS003G020082P01LogY ^ 2))))) = N3.frac (786114450730091192707090657520946749563081146316292404763949385586351130325054322800045585322299014844352107127108402560073769210954415785896136406103244387) (99379693564857220954617498426372739187636636167963192881486394610552204750173774881694024026572458344236321782066833230135542154866979360317923575450681999360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (99379693564857220954617498426372739187636636167963192881486394610552204750173774881694024026572458344236321782066833230135542154866979360317923575450681999360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1108243487818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (99379693564857220954617498426372739187636636167963192881486394610552204750173774881694024026572458344236321782066833230135542154866979360317923575450681999360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((786114450730091192707090657520946749563081146316292404763949385586351130325054322800045585322299014844352107127108402560073769210954415785896136406103244387 : Int) * 1108243487818 + (1 : Int) * 99379693564857220954617498426372739187636636167963192881486394610552204750173774881694024026572458344236321782066833230135542154866979360317923575450681999360) * (99379693564857220954617498426372739187636636167963192881486394610552204750173774881694024026572458344236321782066833230135542154866979360317923575450681999360 : Int) = (786114450819764350868862536788745326019153297946784789632997952400626184085397523241712640136590355848625603392411157131596173285890536408971120189556407907 : Int) * 99379693564857220954617498426372739187636636167963192881486394610552204750173774881694024026572458344236321782066833230135542154866979360317923575450681999360 * 1108243487818 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogP6) / ((1 : Rat) - (q11EdgeS003G020082P01LogY ^ 2))))) + ((q11EdgeS003G020082P01LogUp - q11EdgeS003G020082P01LogDown) / q11EdgeS003G020082P01LogDown)) = N3.frac (786114450819764350868862536788745326019153297946784789632997952400626184085397523241712640136590355848625603392411157131596173285890536408971120189556407907) (99379693564857220954617498426372739187636636167963192881486394610552204750173774881694024026572458344236321782066833230135542154866979360317923575450681999360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G020082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (99379693564857220954617498426372739187636636167963192881486394610552204750173774881694024026572458344236321782066833230135542154866979360317923575450681999360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (9477586132512781234227895586621545714152968994900054252766265355162830805795075882119562533051725229667312792021449397100023475157449661285202367348736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((786114450819764350868862536788745326019153297946784789632997952400626184085397523241712640136590355848625603392411157131596173285890536408971120189556407907 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 99379693564857220954617498426372739187636636167963192881486394610552204750173774881694024026572458344236321782066833230135542154866979360317923575450681999360) * (9477586132512781234227895586621545714152968994900054252766265355162830805795075882119562533051725229667312792021449397100023475157449661285202367348736000000000000000000000 : Int) = (13213693928680802392159358657782356825254023248539828507163564198633363016390067525386819164722152018062559116376634361407883881695511978323599132999072091711741410394813171 : Int) * 99379693564857220954617498426372739187636636167963192881486394610552204750173774881694024026572458344236321782066833230135542154866979360317923575450681999360 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogP6) / ((1 : Rat) - (q11EdgeS003G020082P01LogY ^ 2))))) + ((q11EdgeS003G020082P01LogUp - q11EdgeS003G020082P01LogDown) / q11EdgeS003G020082P01LogDown)) + ((q11EdgeS003G020082P01LogK : Rat) * L2.hi)) = N3.frac (13213693928680802392159358657782356825254023248539828507163564198633363016390067525386819164722152018062559116376634361407883881695511978323599132999072091711741410394813171) (9477586132512781234227895586621545714152968994900054252766265355162830805795075882119562533051725229667312792021449397100023475157449661285202367348736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (9477586132512781234227895586621545714152968994900054252766265355162830805795075882119562533051725229667312792021449397100023475157449661285202367348736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1532944139711 : Int) * 9477586132512781234227895586621545714152968994900054252766265355162830805795075882119562533051725229667312792021449397100023475157449661285202367348736000000000000000000000 ≤ (13213693928672250493359411752033937240017984203085994091302930228589220797680247437507716773404990833753246029679387828435001451004148033275718277571300889342944504195271949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6565502539399706737159337847116445705815512901593193522260389391900513300825271615055082045678242914126707940955159663351462503421131158067329300082066908576721607982055424 rfl
  have hInt114 : (13213693928672250493359411752033937240017984203085994091302930228589220797680247437507716773404990833753246029679387828435001451004148033275718277571300889342944504195271949 : Int) * 1099511627776 < ((1532944139711 : Int)+1) * 9477586132512781234227895586621545714152968994900054252766265355162830805795075882119562533051725229667312792021449397100023475157449661285202367348736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2912083593113074497068557739505100008337456093306860730505875963262317504969804267064480487373482315540604851066289733748560971736318503217873067266669091423278392017944575 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogP6) / ((1 : Rat) - (q11EdgeS003G020082P01LogY ^ 2))))) + ((q11EdgeS003G020082P01LogK : Rat) * L2.lo))) = N3.frac (1532944139711) 1099511627776 := root129_rdn_cert (1532944139711 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (9477586132512781234227895586621545714152968994900054252766265355162830805795075882119562533051725229667312792021449397100023475157449661285202367348736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1532944139713 : Int)-1) * 9477586132512781234227895586621545714152968994900054252766265355162830805795075882119562533051725229667312792021449397100023475157449661285202367348736000000000000000000000 < (13213693928680802392159358657782356825254023248539828507163564198633363016390067525386819164722152018062559116376634361407883881695511978323599132999072091711741410394813171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6490828576992168824750711962810968037301275150388907632050157504016169915085433503841541955923299915367942315120128102384511313496175107478166444945924314787076473614237695 rfl
  have hInt118 : (13213693928680802392159358657782356825254023248539828507163564198633363016390067525386819164722152018062559116376634361407883881695511978323599132999072091711741410394813171 : Int) * 1099511627776 ≤ (1532944139713 : Int) * 9477586132512781234227895586621545714152968994900054252766265355162830805795075882119562533051725229667312792021449397100023475157449661285202367348736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2986757555520612409477183623810577676851693844511146620716107851146660890709642378278020577128425314299370476901321294715512161661274553807035922402811685212923526385762304 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogP6) / ((1 : Rat) - (q11EdgeS003G020082P01LogY ^ 2))))) + ((q11EdgeS003G020082P01LogUp - q11EdgeS003G020082P01LogDown) / q11EdgeS003G020082P01LogDown)) + ((q11EdgeS003G020082P01LogK : Rat) * L2.hi))) = N3.frac (1532944139713) 1099511627776 := root129_rup_cert (1532944139713 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G020082P01LogPositive.lo = N3.frac (1532944139711) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G020082P01LogPositive.hi = N3.frac (1532944139713) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1532944139711 : Int) * 1099511627776 = (1532944139711 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogP6) / ((1 : Rat) - (q11EdgeS003G020082P01LogY ^ 2))))) + ((q11EdgeS003G020082P01LogK : Rat) * L2.lo))) = q11EdgeS003G020082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1532944139713 : Int) * 1099511627776 = (1532944139713 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082P01LogY * q11EdgeS003G020082P01LogP6) / ((1 : Rat) - (q11EdgeS003G020082P01LogY ^ 2))))) + ((q11EdgeS003G020082P01LogUp - q11EdgeS003G020082P01LogDown) / q11EdgeS003G020082P01LogDown)) + ((q11EdgeS003G020082P01LogK : Rat) * L2.hi))) = q11EdgeS003G020082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G020082P01LogValue : QI := ⟨((1532944139711 : Rat) / 1099511627776), ((1532944139713 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G020082P01LogValue_exact : logI q11EdgeS003G020082P01LogArgument = q11EdgeS003G020082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G020082P01LogArgument q11EdgeS003G020082P01LogK q11EdgeS003G020082P01LogPositive q11EdgeS003G020082P01LogValue q11EdgeS003G020082P01LogK_exact q11EdgeS003G020082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P01LogArgument = N3.frac (1634916053616198192699403284559226081967809) (405508633966152954889258393564596006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (405508633966152954889258393564596006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405508633966152954889258393564596006249999 rfl
  have hInt7 : (0 : Int) * 405508633966152954889258393564596006250000 < (1634916053616198192699403284559226081967809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1634916053616198192699403284559226081967808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G020082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082P01LogPositive.lo = N3.frac (1532944139711) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G020082P01LogPositive.hi = N3.frac (1532944139713) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G020082P01LogValue.lo = N3.frac (1532944139711) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G020082P01LogValue.hi = N3.frac (1532944139713) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1532944139711 : Int) * 1099511627776 = (1532944139711 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G020082P01LogPositive.lo = q11EdgeS003G020082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1532944139713 : Int) * 1099511627776 = (1532944139713 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G020082P01LogPositive.hi = q11EdgeS003G020082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G020082P01AtanMagnitude : Rat := ((1263429951792676172447 : Rat) / 196623524862500000000)
def q11EdgeS003G020082P01AtanReduced : Rat := ((196623524862500000000 : Rat) / 1263429951792676172447)
def q11EdgeS003G020082P01AtanRatio : Rat := ((-476935852342676172447 : Rat) / 5250343332033204689788)
def q11EdgeS003G020082P01AtanDown : Rat := ((-99878518831 : Rat) / 1099511627776)
def q11EdgeS003G020082P01AtanUp : Rat := ((-49939259415 : Rat) / 549755813888)
def q11EdgeS003G020082P01AtanIndex : Nat := 1
theorem q11EdgeS003G020082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G020082P01AtanArgument = q11EdgeS003G020082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G020082P01AtanArgument = N3.frac (1263429951792676172447) (196623524862500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (196623524862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196623524862499999999 rfl
  have hInt5 : (0 : Int) * 196623524862500000000 ≤ (1263429951792676172447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1263429951792676172447 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G020082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G020082P01AtanMagnitude = N3.frac (1263429951792676172447) (196623524862500000000) := rfl
  have hInt8 : (196623524862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (196623524862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1263429951792676172447 : Int) * 196623524862500000000 = (1263429951792676172447 : Int) * 196623524862500000000 := rfl
  have hBridge11 : q11EdgeS003G020082P01AtanArgument = q11EdgeS003G020082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G020082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G020082P01AtanMagnitude = q11EdgeS003G020082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G020082P01AtanMagnitude = N3.frac (1263429951792676172447) (196623524862500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (196623524862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196623524862499999999 rfl
  have hInt5 : (1 : Int) * 196623524862500000000 < (1263429951792676172447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1066806426930176172446 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G020082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (196623524862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1263429951792676172447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1263429951792676172447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 196623524862500000000 * (1263429951792676172447 : Int) = (196623524862500000000 : Int) * 1 * (1263429951792676172447 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G020082P01AtanMagnitude) = N3.frac (196623524862500000000) (1263429951792676172447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G020082P01AtanReduced = N3.frac (196623524862500000000) (1263429951792676172447) := rfl
  have hInt14 : (1263429951792676172447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1263429951792676172447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (196623524862500000000 : Int) * 1263429951792676172447 = (196623524862500000000 : Int) * 1263429951792676172447 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G020082P01AtanMagnitude) = q11EdgeS003G020082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G020082P01AtanIndex_exact : atIdx q11EdgeS003G020082P01AtanReduced = q11EdgeS003G020082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G020082P01AtanReduced = N3.frac (196623524862500000000) (1263429951792676172447) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1263429951792676172447 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1263429951792676172446 rfl
  have hInt12 : (1 : Int) * 1263429951792676172447 ≤ (196623524862500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 309558247107323827553 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G020082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1263429951792676172447 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1263429951792676172446 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (196623524862500000000 : Int) * 8 < (3 : Int) * 1263429951792676172447 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2217301656478028517340 rfl
  have hBridge25 : q11EdgeS003G020082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G020082P01AtanIndex]
theorem q11EdgeS003G020082P01AtanRatio_exact : (q11EdgeS003G020082P01AtanReduced - (q11EdgeS003G020082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G020082P01AtanReduced * ((q11EdgeS003G020082P01AtanIndex : Rat) / 4)) = q11EdgeS003G020082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G020082P01AtanReduced = N3.frac (196623524862500000000) (1263429951792676172447) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G020082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G020082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G020082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G020082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1263429951792676172447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5053719807170704689788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((196623524862500000000 : Int) * 4 - (1 : Int) * 1263429951792676172447) * (5053719807170704689788 : Int) = (-476935852342676172447 : Int) * 1263429951792676172447 * 4 := rfl
  have hBridge16 : (q11EdgeS003G020082P01AtanReduced - ((q11EdgeS003G020082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-476935852342676172447) (5053719807170704689788) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1263429951792676172447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1263429951792676172447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (196623524862500000000 : Int) * (1 : Int) * (1263429951792676172447 : Int) = (49155881215625000000 : Int) * 1263429951792676172447 * 4 := rfl
  have hBridge22 : (q11EdgeS003G020082P01AtanReduced * ((q11EdgeS003G020082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (49155881215625000000) (1263429951792676172447) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1263429951792676172447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1263429951792676172447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1263429951792676172447 + (49155881215625000000 : Int) * 1) * (1263429951792676172447 : Int) = (1312585833008301172447 : Int) * 1 * 1263429951792676172447 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G020082P01AtanReduced * ((q11EdgeS003G020082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1312585833008301172447) (1263429951792676172447) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5053719807170704689788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1263429951792676172447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5250343332033204689788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1312585833008301172447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-476935852342676172447 : Int) * 1263429951792676172447 * (5250343332033204689788 : Int) = (-476935852342676172447 : Int) * 5053719807170704689788 * (1312585833008301172447 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082P01AtanReduced - ((q11EdgeS003G020082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082P01AtanReduced * ((q11EdgeS003G020082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-476935852342676172447) (5250343332033204689788) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G020082P01AtanRatio = N3.frac (-476935852342676172447) (5250343332033204689788) := rfl
  have hInt35 : (5250343332033204689788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5250343332033204689788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-476935852342676172447 : Int) * 5250343332033204689788 = (-476935852342676172447 : Int) * 5250343332033204689788 := rfl
  have hBridge38 : ((q11EdgeS003G020082P01AtanReduced - ((q11EdgeS003G020082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082P01AtanReduced * ((q11EdgeS003G020082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G020082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G020082P01AtanDown_exact : rdn q11EdgeS003G020082P01AtanRatio = q11EdgeS003G020082P01AtanDown := by
  have hBridge1 : q11EdgeS003G020082P01AtanRatio = N3.frac (-476935852342676172447) (5250343332033204689788) := rfl
  have hInt2 : 0 < (5250343332033204689788 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-99878518831 : Int) * 5250343332033204689788 ≤ (-476935852342676172447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3663858807018020309956 rfl
  have hInt4 : (-476935852342676172447 : Int) * 1099511627776 < ((-99878518831 : Int)+1) * 5250343332033204689788 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1586484525015184379831 rfl
  have hBridge5 : (rdn q11EdgeS003G020082P01AtanRatio) = N3.frac (-99878518831) 1099511627776 := root129_rdn_cert (-99878518831 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082P01AtanDown = N3.frac (-99878518831) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-99878518831 : Int) * 1099511627776 = (-99878518831 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G020082P01AtanRatio) = q11EdgeS003G020082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G020082P01AtanUp_exact : rup q11EdgeS003G020082P01AtanRatio = q11EdgeS003G020082P01AtanUp := by
  have hBridge1 : q11EdgeS003G020082P01AtanRatio = N3.frac (-476935852342676172447) (5250343332033204689788) := rfl
  have hInt2 : 0 < (5250343332033204689788 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-99878518830 : Int)-1) * 5250343332033204689788 < (-476935852342676172447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3663858807018020309955 rfl
  have hInt4 : (-476935852342676172447 : Int) * 1099511627776 ≤ (-99878518830 : Int) * 5250343332033204689788 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1586484525015184379832 rfl
  have hBridge5 : (rup q11EdgeS003G020082P01AtanRatio) = N3.frac (-99878518830) 1099511627776 := root129_rup_cert (-99878518830 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082P01AtanUp = N3.frac (-49939259415) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-99878518830 : Int) * 549755813888 = (-49939259415 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G020082P01AtanRatio) = q11EdgeS003G020082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G020082P01AtanH0 : Rat := ((1274715173755049079901581170845143778453256257539849959704449751956550254859074961355324104367629397136748353729478788260659 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G020082P01AtanH1 : Rat := ((350703148810568095385491751021113665038122355951086550011410153625861472178869373510897521070409901 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G020082P01AtanH2 : Rat := ((173893450605133119516172428882176946828358656820977523850248720317985699699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G020082P01AtanH3 : Rat := ((143766318953904227156650607583220120964160092101375 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G020082P01AtanH4 : Rat := ((13208402549046051127308887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G020082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082P01AtanP1 : Rat := ((9975718523874421606561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G020082P01AtanP2 : Rat := ((99514960067571269164728585204826720278246721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G020082P01AtanP3 : Rat := ((992733230548694072688341115995761392515370684641038137717150336481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G020082P01AtanP4 : Rat := ((9903227277250304300720273551562045863706862233094504711324660602382696503791477747251841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G020082P01AtanP5 : Rat := ((98791807795804313025993723963106445774776360436104513574894977510094496701953523794195124409043078909884928801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G020082P01AtanP6 : Rat := ((985519267035646578424568504251872311197454327191606729496007682275781189861266970999920458706855711997958446815711356908811519463361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G020082P01AtanH6_exact : hsum (-q11EdgeS003G020082P01AtanDown ^ 2) 6 0 = q11EdgeS003G020082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G020082P01AtanDown = N3.frac (-99878518831) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99878518831 : Int) * (-99878518831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9975718523874421606561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P01AtanDown ^ 2) = (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) := pow_two q11EdgeS003G020082P01AtanDown
  have hBridge8 : (q11EdgeS003G020082P01AtanDown ^ 2) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P01AtanDown ^ 2)) = N3.frac (-9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G020082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G020082P01AtanH5_exact : hsum (-q11EdgeS003G020082P01AtanDown ^ 2) 5 1 = q11EdgeS003G020082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G020082P01AtanDown = N3.frac (-99878518831) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99878518831 : Int) * (-99878518831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9975718523874421606561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P01AtanDown ^ 2) = (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) := pow_two q11EdgeS003G020082P01AtanDown
  have hBridge8 : (q11EdgeS003G020082P01AtanDown ^ 2) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P01AtanDown ^ 2)) = N3.frac (-9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9975718523874421606561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P01AtanDown ^ 2)) * q11EdgeS003G020082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082P01AtanDown ^ 2)) * q11EdgeS003G020082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082P01AtanDown ^ 2)) * q11EdgeS003G020082P01AtanH6)) = q11EdgeS003G020082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P01AtanDown ^ 2) 5 0 q11EdgeS003G020082P01AtanH6 q11EdgeS003G020082P01AtanH5 q11EdgeS003G020082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cf79042a213fc7c6 : q11EdgeS003G020082P01AtanH4 = N3.frac (13208402549046051127308887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G020082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P01AtanH4_exact : hsum (-q11EdgeS003G020082P01AtanDown ^ 2) 4 2 = q11EdgeS003G020082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G020082P01AtanDown = N3.frac (-99878518831) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99878518831 : Int) * (-99878518831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9975718523874421606561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P01AtanDown ^ 2) = (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) := pow_two q11EdgeS003G020082P01AtanDown
  have hBridge8 : (q11EdgeS003G020082P01AtanDown ^ 2) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P01AtanDown ^ 2)) = N3.frac (-9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P01AtanH4 = N3.frac (13208402549046051127308887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cf79042a213fc7c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9975718523874421606561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9975718523874421606561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P01AtanDown ^ 2)) * q11EdgeS003G020082P01AtanH5) = N3.frac (-9975718523874421606561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9975718523874421606561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13208402549046051127308887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082P01AtanDown ^ 2)) * q11EdgeS003G020082P01AtanH5)) = N3.frac (13208402549046051127308887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13208402549046051127308887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13208402549046051127308887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082P01AtanDown ^ 2)) * q11EdgeS003G020082P01AtanH5)) = q11EdgeS003G020082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P01AtanDown ^ 2) 4 1 q11EdgeS003G020082P01AtanH5 q11EdgeS003G020082P01AtanH4 q11EdgeS003G020082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dbd3d94b9a7a3000 : q11EdgeS003G020082P01AtanH3 = N3.frac (143766318953904227156650607583220120964160092101375) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G020082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P01AtanH3_exact : hsum (-q11EdgeS003G020082P01AtanDown ^ 2) 3 3 = q11EdgeS003G020082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G020082P01AtanDown = N3.frac (-99878518831) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99878518831 : Int) * (-99878518831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9975718523874421606561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P01AtanDown ^ 2) = (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) := pow_two q11EdgeS003G020082P01AtanDown
  have hBridge8 : (q11EdgeS003G020082P01AtanDown ^ 2) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P01AtanDown ^ 2)) = N3.frac (-9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P01AtanH3 = N3.frac (143766318953904227156650607583220120964160092101375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dbd3d94b9a7a3000
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P01AtanH4 = N3.frac (13208402549046051127308887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cf79042a213fc7c6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9975718523874421606561 : Int) * (13208402549046051127308887 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-131763305979308820787741550813128283111032807607 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P01AtanDown ^ 2)) * q11EdgeS003G020082P01AtanH4) = N3.frac (-131763305979308820787741550813128283111032807607) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-131763305979308820787741550813128283111032807607 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143766318953904227156650607583220120964160092101375 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082P01AtanDown ^ 2)) * q11EdgeS003G020082P01AtanH4)) = N3.frac (143766318953904227156650607583220120964160092101375) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143766318953904227156650607583220120964160092101375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143766318953904227156650607583220120964160092101375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082P01AtanDown ^ 2)) * q11EdgeS003G020082P01AtanH4)) = q11EdgeS003G020082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P01AtanDown ^ 2) 3 2 q11EdgeS003G020082P01AtanH4 q11EdgeS003G020082P01AtanH3 q11EdgeS003G020082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_288e4934bf989d20 : q11EdgeS003G020082P01AtanH2 = N3.frac (173893450605133119516172428882176946828358656820977523850248720317985699699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G020082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P01AtanH2_exact : hsum (-q11EdgeS003G020082P01AtanDown ^ 2) 2 4 = q11EdgeS003G020082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G020082P01AtanDown = N3.frac (-99878518831) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99878518831 : Int) * (-99878518831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9975718523874421606561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P01AtanDown ^ 2) = (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) := pow_two q11EdgeS003G020082P01AtanDown
  have hBridge8 : (q11EdgeS003G020082P01AtanDown ^ 2) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P01AtanDown ^ 2)) = N3.frac (-9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P01AtanH2 = N3.frac (173893450605133119516172428882176946828358656820977523850248720317985699699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_288e4934bf989d20
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P01AtanH3 = N3.frac (143766318953904227156650607583220120964160092101375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dbd3d94b9a7a3000
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9975718523874421606561 : Int) * (143766318953904227156650607583220120964160092101375 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-204881761585385822514804738274397247712449793941750600758058721996731625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P01AtanDown ^ 2)) * q11EdgeS003G020082P01AtanH3) = N3.frac (-204881761585385822514804738274397247712449793941750600758058721996731625) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-204881761585385822514804738274397247712449793941750600758058721996731625 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173893450605133119516172428882176946828358656820977523850248720317985699699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082P01AtanDown ^ 2)) * q11EdgeS003G020082P01AtanH3)) = N3.frac (173893450605133119516172428882176946828358656820977523850248720317985699699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173893450605133119516172428882176946828358656820977523850248720317985699699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173893450605133119516172428882176946828358656820977523850248720317985699699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082P01AtanDown ^ 2)) * q11EdgeS003G020082P01AtanH3)) = q11EdgeS003G020082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P01AtanDown ^ 2) 2 3 q11EdgeS003G020082P01AtanH3 q11EdgeS003G020082P01AtanH2 q11EdgeS003G020082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fa5878aca036b94f : q11EdgeS003G020082P01AtanH1 = N3.frac (350703148810568095385491751021113665038122355951086550011410153625861472178869373510897521070409901) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G020082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P01AtanH1_exact : hsum (-q11EdgeS003G020082P01AtanDown ^ 2) 1 5 = q11EdgeS003G020082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G020082P01AtanDown = N3.frac (-99878518831) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99878518831 : Int) * (-99878518831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9975718523874421606561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P01AtanDown ^ 2) = (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) := pow_two q11EdgeS003G020082P01AtanDown
  have hBridge8 : (q11EdgeS003G020082P01AtanDown ^ 2) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P01AtanDown ^ 2)) = N3.frac (-9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P01AtanH1 = N3.frac (350703148810568095385491751021113665038122355951086550011410153625861472178869373510897521070409901) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa5878aca036b94f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P01AtanH2 = N3.frac (173893450605133119516172428882176946828358656820977523850248720317985699699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_288e4934bf989d20
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-9975718523874421606561 : Int) * (173893450605133119516172428882176946828358656820977523850248720317985699699 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1734712116382068209686830496862433871323890237761157029851711664804782574936317242891223274125139 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P01AtanDown ^ 2)) * q11EdgeS003G020082P01AtanH2) = N3.frac (-1734712116382068209686830496862433871323890237761157029851711664804782574936317242891223274125139) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1734712116382068209686830496862433871323890237761157029851711664804782574936317242891223274125139 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350703148810568095385491751021113665038122355951086550011410153625861472178869373510897521070409901 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082P01AtanDown ^ 2)) * q11EdgeS003G020082P01AtanH2)) = N3.frac (350703148810568095385491751021113665038122355951086550011410153625861472178869373510897521070409901) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350703148810568095385491751021113665038122355951086550011410153625861472178869373510897521070409901 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350703148810568095385491751021113665038122355951086550011410153625861472178869373510897521070409901 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082P01AtanDown ^ 2)) * q11EdgeS003G020082P01AtanH2)) = q11EdgeS003G020082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P01AtanDown ^ 2) 1 4 q11EdgeS003G020082P01AtanH2 q11EdgeS003G020082P01AtanH1 q11EdgeS003G020082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_730de6fce7391a86 : q11EdgeS003G020082P01AtanH0 = N3.frac (1274715173755049079901581170845143778453256257539849959704449751956550254859074961355324104367629397136748353729478788260659) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G020082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P01AtanH0_exact : hsum (-q11EdgeS003G020082P01AtanDown ^ 2) 0 6 = q11EdgeS003G020082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G020082P01AtanDown = N3.frac (-99878518831) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99878518831 : Int) * (-99878518831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9975718523874421606561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P01AtanDown ^ 2) = (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) := pow_two q11EdgeS003G020082P01AtanDown
  have hBridge8 : (q11EdgeS003G020082P01AtanDown ^ 2) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P01AtanDown ^ 2)) = N3.frac (-9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P01AtanH0 = N3.frac (1274715173755049079901581170845143778453256257539849959704449751956550254859074961355324104367629397136748353729478788260659) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_730de6fce7391a86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P01AtanH1 = N3.frac (350703148810568095385491751021113665038122355951086550011410153625861472178869373510897521070409901) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa5878aca036b94f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-9975718523874421606561 : Int) * (350703148810568095385491751021113665038122355951086550011410153625861472178869373510897521070409901 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-3498515897970671978098819296347099339948109910615679146726629531070318039261429986350345506038829424023716397031220960461 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P01AtanDown ^ 2)) * q11EdgeS003G020082P01AtanH1) = N3.frac (-3498515897970671978098819296347099339948109910615679146726629531070318039261429986350345506038829424023716397031220960461) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-3498515897970671978098819296347099339948109910615679146726629531070318039261429986350345506038829424023716397031220960461 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1274715173755049079901581170845143778453256257539849959704449751956550254859074961355324104367629397136748353729478788260659 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082P01AtanDown ^ 2)) * q11EdgeS003G020082P01AtanH1)) = N3.frac (1274715173755049079901581170845143778453256257539849959704449751956550254859074961355324104367629397136748353729478788260659) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1274715173755049079901581170845143778453256257539849959704449751956550254859074961355324104367629397136748353729478788260659 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1274715173755049079901581170845143778453256257539849959704449751956550254859074961355324104367629397136748353729478788260659 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082P01AtanDown ^ 2)) * q11EdgeS003G020082P01AtanH1)) = q11EdgeS003G020082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P01AtanDown ^ 2) 0 5 q11EdgeS003G020082P01AtanH1 q11EdgeS003G020082P01AtanH0 q11EdgeS003G020082P01AtanH1_exact hBridge33
theorem q11EdgeS003G020082P01AtanP0_exact : (q11EdgeS003G020082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G020082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G020082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f3fc3fdcb84f8ff6 : q11EdgeS003G020082P01AtanP1 = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G020082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P01AtanP1_exact : (q11EdgeS003G020082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G020082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G020082P01AtanP1 = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f3fc3fdcb84f8ff6
  have hBridge2 : q11EdgeS003G020082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082P01AtanDown = N3.frac (-99878518831) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99878518831 : Int) * (-99878518831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9975718523874421606561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P01AtanDown ^ 2) = (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) := pow_two q11EdgeS003G020082P01AtanDown
  have hBridge10 : (q11EdgeS003G020082P01AtanDown ^ 2) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9975718523874421606561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9975718523874421606561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P01AtanP0 * (q11EdgeS003G020082P01AtanDown ^ 2)) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9975718523874421606561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9975718523874421606561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P01AtanP0 * (q11EdgeS003G020082P01AtanDown ^ 2)) = q11EdgeS003G020082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P01AtanDown ^ 2) 0 q11EdgeS003G020082P01AtanP0 q11EdgeS003G020082P01AtanP1 q11EdgeS003G020082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fd59416731d41a74 : q11EdgeS003G020082P01AtanP2 = N3.frac (99514960067571269164728585204826720278246721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G020082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P01AtanP2_exact : (q11EdgeS003G020082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G020082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G020082P01AtanP2 = N3.frac (99514960067571269164728585204826720278246721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fd59416731d41a74
  have hBridge2 : q11EdgeS003G020082P01AtanP1 = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f3fc3fdcb84f8ff6
  have hBridge3 : q11EdgeS003G020082P01AtanDown = N3.frac (-99878518831) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99878518831 : Int) * (-99878518831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9975718523874421606561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P01AtanDown ^ 2) = (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) := pow_two q11EdgeS003G020082P01AtanDown
  have hBridge10 : (q11EdgeS003G020082P01AtanDown ^ 2) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9975718523874421606561 : Int) * (9975718523874421606561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (99514960067571269164728585204826720278246721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P01AtanP1 * (q11EdgeS003G020082P01AtanDown ^ 2)) = N3.frac (99514960067571269164728585204826720278246721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99514960067571269164728585204826720278246721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (99514960067571269164728585204826720278246721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P01AtanP1 * (q11EdgeS003G020082P01AtanDown ^ 2)) = q11EdgeS003G020082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P01AtanDown ^ 2) 1 q11EdgeS003G020082P01AtanP1 q11EdgeS003G020082P01AtanP2 q11EdgeS003G020082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0dc517d916d4137f : q11EdgeS003G020082P01AtanP3 = N3.frac (992733230548694072688341115995761392515370684641038137717150336481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G020082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P01AtanP3_exact : (q11EdgeS003G020082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G020082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G020082P01AtanP3 = N3.frac (992733230548694072688341115995761392515370684641038137717150336481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0dc517d916d4137f
  have hBridge2 : q11EdgeS003G020082P01AtanP2 = N3.frac (99514960067571269164728585204826720278246721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fd59416731d41a74
  have hBridge3 : q11EdgeS003G020082P01AtanDown = N3.frac (-99878518831) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99878518831 : Int) * (-99878518831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9975718523874421606561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P01AtanDown ^ 2) = (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) := pow_two q11EdgeS003G020082P01AtanDown
  have hBridge10 : (q11EdgeS003G020082P01AtanDown ^ 2) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99514960067571269164728585204826720278246721 : Int) * (9975718523874421606561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (992733230548694072688341115995761392515370684641038137717150336481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P01AtanP2 * (q11EdgeS003G020082P01AtanDown ^ 2)) = N3.frac (992733230548694072688341115995761392515370684641038137717150336481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (992733230548694072688341115995761392515370684641038137717150336481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (992733230548694072688341115995761392515370684641038137717150336481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P01AtanP2 * (q11EdgeS003G020082P01AtanDown ^ 2)) = q11EdgeS003G020082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P01AtanDown ^ 2) 2 q11EdgeS003G020082P01AtanP2 q11EdgeS003G020082P01AtanP3 q11EdgeS003G020082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d8d676a2e386c2e4 : q11EdgeS003G020082P01AtanP4 = N3.frac (9903227277250304300720273551562045863706862233094504711324660602382696503791477747251841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G020082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P01AtanP4_exact : (q11EdgeS003G020082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G020082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G020082P01AtanP4 = N3.frac (9903227277250304300720273551562045863706862233094504711324660602382696503791477747251841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d8d676a2e386c2e4
  have hBridge2 : q11EdgeS003G020082P01AtanP3 = N3.frac (992733230548694072688341115995761392515370684641038137717150336481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0dc517d916d4137f
  have hBridge3 : q11EdgeS003G020082P01AtanDown = N3.frac (-99878518831) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99878518831 : Int) * (-99878518831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9975718523874421606561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P01AtanDown ^ 2) = (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) := pow_two q11EdgeS003G020082P01AtanDown
  have hBridge10 : (q11EdgeS003G020082P01AtanDown ^ 2) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (992733230548694072688341115995761392515370684641038137717150336481 : Int) * (9975718523874421606561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9903227277250304300720273551562045863706862233094504711324660602382696503791477747251841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P01AtanP3 * (q11EdgeS003G020082P01AtanDown ^ 2)) = N3.frac (9903227277250304300720273551562045863706862233094504711324660602382696503791477747251841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9903227277250304300720273551562045863706862233094504711324660602382696503791477747251841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9903227277250304300720273551562045863706862233094504711324660602382696503791477747251841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P01AtanP3 * (q11EdgeS003G020082P01AtanDown ^ 2)) = q11EdgeS003G020082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P01AtanDown ^ 2) 3 q11EdgeS003G020082P01AtanP3 q11EdgeS003G020082P01AtanP4 q11EdgeS003G020082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_02172e1f9844d43c : q11EdgeS003G020082P01AtanP5 = N3.frac (98791807795804313025993723963106445774776360436104513574894977510094496701953523794195124409043078909884928801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G020082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P01AtanP5_exact : (q11EdgeS003G020082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G020082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G020082P01AtanP5 = N3.frac (98791807795804313025993723963106445774776360436104513574894977510094496701953523794195124409043078909884928801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_02172e1f9844d43c
  have hBridge2 : q11EdgeS003G020082P01AtanP4 = N3.frac (9903227277250304300720273551562045863706862233094504711324660602382696503791477747251841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d8d676a2e386c2e4
  have hBridge3 : q11EdgeS003G020082P01AtanDown = N3.frac (-99878518831) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99878518831 : Int) * (-99878518831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9975718523874421606561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P01AtanDown ^ 2) = (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) := pow_two q11EdgeS003G020082P01AtanDown
  have hBridge10 : (q11EdgeS003G020082P01AtanDown ^ 2) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9903227277250304300720273551562045863706862233094504711324660602382696503791477747251841 : Int) * (9975718523874421606561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (98791807795804313025993723963106445774776360436104513574894977510094496701953523794195124409043078909884928801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P01AtanP4 * (q11EdgeS003G020082P01AtanDown ^ 2)) = N3.frac (98791807795804313025993723963106445774776360436104513574894977510094496701953523794195124409043078909884928801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98791807795804313025993723963106445774776360436104513574894977510094496701953523794195124409043078909884928801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (98791807795804313025993723963106445774776360436104513574894977510094496701953523794195124409043078909884928801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P01AtanP4 * (q11EdgeS003G020082P01AtanDown ^ 2)) = q11EdgeS003G020082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P01AtanDown ^ 2) 4 q11EdgeS003G020082P01AtanP4 q11EdgeS003G020082P01AtanP5 q11EdgeS003G020082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e090ca1a1a1cb63d : q11EdgeS003G020082P01AtanP6 = N3.frac (985519267035646578424568504251872311197454327191606729496007682275781189861266970999920458706855711997958446815711356908811519463361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G020082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P01AtanP6_exact : (q11EdgeS003G020082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G020082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G020082P01AtanP6 = N3.frac (985519267035646578424568504251872311197454327191606729496007682275781189861266970999920458706855711997958446815711356908811519463361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e090ca1a1a1cb63d
  have hBridge2 : q11EdgeS003G020082P01AtanP5 = N3.frac (98791807795804313025993723963106445774776360436104513574894977510094496701953523794195124409043078909884928801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_02172e1f9844d43c
  have hBridge3 : q11EdgeS003G020082P01AtanDown = N3.frac (-99878518831) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99878518831 : Int) * (-99878518831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9975718523874421606561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P01AtanDown ^ 2) = (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanDown) := pow_two q11EdgeS003G020082P01AtanDown
  have hBridge10 : (q11EdgeS003G020082P01AtanDown ^ 2) = N3.frac (9975718523874421606561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98791807795804313025993723963106445774776360436104513574894977510094496701953523794195124409043078909884928801 : Int) * (9975718523874421606561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (985519267035646578424568504251872311197454327191606729496007682275781189861266970999920458706855711997958446815711356908811519463361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P01AtanP5 * (q11EdgeS003G020082P01AtanDown ^ 2)) = N3.frac (985519267035646578424568504251872311197454327191606729496007682275781189861266970999920458706855711997958446815711356908811519463361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (985519267035646578424568504251872311197454327191606729496007682275781189861266970999920458706855711997958446815711356908811519463361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (985519267035646578424568504251872311197454327191606729496007682275781189861266970999920458706855711997958446815711356908811519463361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P01AtanP5 * (q11EdgeS003G020082P01AtanDown ^ 2)) = q11EdgeS003G020082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P01AtanDown ^ 2) 5 q11EdgeS003G020082P01AtanP5 q11EdgeS003G020082P01AtanP6 q11EdgeS003G020082P01AtanP5_exact hBridge19
def q11EdgeS003G020082P01AtanSeries : QI := ⟨((-153916401755482848514917311194779730092208795599697920691270339376541011255876602127345905731371593396716607905065296699241148661163441948214088265446048285669 : Rat) / (495 * 2 ^ 520)), ((-153916401753930086991539800900792906802397461322130908225279186915727548392156722558649988964946955064348632433365936820235267755648641314071026293880471534619 : Rat) / (495 * 2 ^ 520))⟩
def q11EdgeS003G020082P01AtanShifted : QI := ⟨((25015975400427301139477436403306558073575243638293274965430557837217304233285946390057410939945063222713802515393914041737481946962650775964599924758143575336960113131492139 : Rat) / (47206878662109375 * 2 ^ 520)), ((25015975400575384018236399524315571735792133513048400212292923839718257816180284900665393636688692495000088153614393995858083847030321947045326296106089407564402296054246613 : Rat) / (47206878662109375 * 2 ^ 520))⟩
def q11EdgeS003G020082P01AtanPositive : QI := ⟨((229504606780309197629818200781897598120575260046643100423836552277563249372662590402725880513859520158699657187021354294364215223955745035450319549812756132473893525178127147 : Rat) / (47206878662109375 * 2 ^ 520)), ((229504606780457280509387328078360906895620414371363056460872537186459861490954043526937656325213306383319552173092495527379661578344987324105827192155808599482034518679252181 : Rat) / (47206878662109375 * 2 ^ 520))⟩
def q11EdgeS003G020082P01AtanValue : QI := ⟨((1557357085319 : Rat) / 1099511627776), ((1557357085321 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7ae5c520a92786dc : q11EdgeS003G020082P01AtanSeries.lo = N3.frac (-153916401755482848514917311194779730092208795599697920691270339376541011255876602127345905731371593396716607905065296699241148661163441948214088265446048285669) (((495 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5339505e4058d824 : q11EdgeS003G020082P01AtanSeries.hi = N3.frac (-153916401753930086991539800900792906802397461322130908225279186915727548392156722558649988964946955064348632433365936820235267755648641314071026293880471534619) (((495 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P01AtanSeries_exact : atser q11EdgeS003G020082P01AtanRatio = q11EdgeS003G020082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G020082P01AtanRatio q11EdgeS003G020082P01AtanDown q11EdgeS003G020082P01AtanUp q11EdgeS003G020082P01AtanH0 q11EdgeS003G020082P01AtanP6 q11EdgeS003G020082P01AtanSeries
    q11EdgeS003G020082P01AtanDown_exact q11EdgeS003G020082P01AtanUp_exact q11EdgeS003G020082P01AtanH0_exact q11EdgeS003G020082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P01AtanDown = N3.frac (-99878518831) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G020082P01AtanUp = N3.frac (-49939259415) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G020082P01AtanH0 = N3.frac (1274715173755049079901581170845143778453256257539849959704449751956550254859074961355324104367629397136748353729478788260659) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_730de6fce7391a86
  have hBridge7 : q11EdgeS003G020082P01AtanP6 = N3.frac (985519267035646578424568504251872311197454327191606729496007682275781189861266970999920458706855711997958446815711356908811519463361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e090ca1a1a1cb63d
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-99878518831 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99878518830 rfl
  have hBridge11 : q11EdgeS003G020082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-99878518831 : Int) * (1274715173755049079901581170845143778453256257539849959704449751956550254859074961355324104367629397136748353729478788260659 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-127316663486055106508279298598931721061146047171962489933255475745285583723739967778968335840190482088751897930077996233107291667969629 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanH0) = N3.frac (-127316663486055106508279298598931721061146047171962489933255475745285583723739967778968335840190482088751897930077996233107291667969629) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G020082P01AtanDown) = N3.frac (99878518831) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-99878518831) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (99878518831 : Int) * (985519267035646578424568504251872311197454327191606729496007682275781189861266970999920458706855711997958446815711356908811519463361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (98432204670933144331438983664970132200942434177669328077113326433502276506794139440533886434454846139588005363838538747677293296551024653050991 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G020082P01AtanDown) * q11EdgeS003G020082P01AtanP6) = N3.frac (98432204670933144331438983664970132200942434177669328077113326433502276506794139440533886434454846139588005363838538747677293296551024653050991) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (98432204670933144331438983664970132200942434177669328077113326433502276506794139440533886434454846139588005363838538747677293296551024653050991 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7571708051610241871649152589613087092380187244436102159777948187192482808214933803117991264188834318429846566449118365205945638196232665619307 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G020082P01AtanDown) * q11EdgeS003G020082P01AtanP6) / (13 : Rat)) = N3.frac (7571708051610241871649152589613087092380187244436102159777948187192482808214933803117991264188834318429846566449118365205945638196232665619307) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt33 : ((-127316663486055106508279298598931721061146047171962489933255475745285583723739967778968335840190482088751897930077996233107291667969629 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (7571708051610241871649152589613087092380187244436102159777948187192482808214933803117991264188834318429846566449118365205945638196232665619307 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (-153916401755482848514917311194779730092208795599697920691270339376541011255876602127345905731371593396716607905065296699241148661163441948214088265446048285669 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanH0) - (((-q11EdgeS003G020082P01AtanDown) * q11EdgeS003G020082P01AtanP6) / (13 : Rat))) = N3.frac (-153916401755482848514917311194779730092208795599697920691270339376541011255876602127345905731371593396716607905065296699241148661163441948214088265446048285669) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt38 : ((-127316663486055106508279298598931721061146047171962489933255475745285583723739967778968335840190482088751897930077996233107291667969629 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (7571708051610241871649152589613087092380187244436102159777948187192482808214933803117991264188834318429846566449118365205945638196232665619307 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (-153916401755475352523946217055326797431145078643476464305898347635402831087171281569365772946906506585365060959090051151140364033981888062032273995107085171739 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanH0) + (((-q11EdgeS003G020082P01AtanDown) * q11EdgeS003G020082P01AtanP6) / (13 : Rat))) = N3.frac (-153916401755475352523946217055326797431145078643476464305898347635402831087171281569365772946906506585365060959090051151140364033981888062032273995107085171739) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-49939259415 : Int) * 1099511627776 - (-99878518831 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G020082P01AtanUp - q11EdgeS003G020082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt48 : ((-153916401755475352523946217055326797431145078643476464305898347635402831087171281569365772946906506585365060959090051151140364033981888062032273995107085171739 : Int) * 1099511627776 + (1 : Int) * ((495 * 2 ^ 520 : Nat) : Int)) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (-153916401753930086991539800900792906802397461322130908225279186915727548392156722558649988964946955064348632433365936820235267755648641314071026293880471534619 : Int) * ((495 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanH0) + (((-q11EdgeS003G020082P01AtanDown) * q11EdgeS003G020082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G020082P01AtanUp - q11EdgeS003G020082P01AtanDown)) = N3.frac (-153916401753930086991539800900792906802397461322130908225279186915727548392156722558649988964946955064348632433365936820235267755648641314071026293880471534619) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G020082P01AtanSeries.lo = N3.frac (-153916401755482848514917311194779730092208795599697920691270339376541011255876602127345905731371593396716607905065296699241148661163441948214088265446048285669) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ae5c520a92786dc
  have hBridge53 : q11EdgeS003G020082P01AtanSeries.hi = N3.frac (-153916401753930086991539800900792906802397461322130908225279186915727548392156722558649988964946955064348632433365936820235267755648641314071026293880471534619) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5339505e4058d824
  have hInt54 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt55 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt56 : (-153916401755482848514917311194779730092208795599697920691270339376541011255876602127345905731371593396716607905065296699241148661163441948214088265446048285669 : Int) * ((495 * 2 ^ 520 : Nat) : Int) = (-153916401755482848514917311194779730092208795599697920691270339376541011255876602127345905731371593396716607905065296699241148661163441948214088265446048285669 : Int) * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanH0) - (((-q11EdgeS003G020082P01AtanDown) * q11EdgeS003G020082P01AtanP6) / (13 : Rat))) = q11EdgeS003G020082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt59 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt60 : (-153916401753930086991539800900792906802397461322130908225279186915727548392156722558649988964946955064348632433365936820235267755648641314071026293880471534619 : Int) * ((495 * 2 ^ 520 : Nat) : Int) = (-153916401753930086991539800900792906802397461322130908225279186915727548392156722558649988964946955064348632433365936820235267755648641314071026293880471534619 : Int) * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G020082P01AtanDown * q11EdgeS003G020082P01AtanH0) + (((-q11EdgeS003G020082P01AtanDown) * q11EdgeS003G020082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G020082P01AtanUp - q11EdgeS003G020082P01AtanDown)) = q11EdgeS003G020082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_01f2bf99efffca2f : q11EdgeS003G020082P01AtanShifted.lo = N3.frac (25015975400427301139477436403306558073575243638293274965430557837217304233285946390057410939945063222713802515393914041737481946962650775964599924758143575336960113131492139) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d037d25ded209b53 : q11EdgeS003G020082P01AtanShifted.hi = N3.frac (25015975400575384018236399524315571735792133513048400212292923839718257816180284900665393636688692495000088153614393995858083847030321947045326296106089407564402296054246613) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P01AtanShifted_exact : atanS q11EdgeS003G020082P01AtanReduced = q11EdgeS003G020082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G020082P01AtanReduced q11EdgeS003G020082P01AtanRatio q11EdgeS003G020082P01AtanIndex q11EdgeS003G020082P01AtanSeries q11EdgeS003G020082P01AtanShifted
    q11EdgeS003G020082P01AtanIndex_exact q11EdgeS003G020082P01AtanRatio_exact q11EdgeS003G020082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G020082P01AtanSeries.lo = N3.frac (-153916401755482848514917311194779730092208795599697920691270339376541011255876602127345905731371593396716607905065296699241148661163441948214088265446048285669) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ae5c520a92786dc
  have hBridge9 : q11EdgeS003G020082P01AtanSeries.hi = N3.frac (-153916401753930086991539800900792906802397461322130908225279186915727548392156722558649988964946955064348632433365936820235267755648641314071026293880471534619) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5339505e4058d824
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt12 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt13 : ((244978663126864154172 : Int) * ((495 * 2 ^ 520 : Nat) : Int) + (-153916401755482848514917311194779730092208795599697920691270339376541011255876602127345905731371593396716607905065296699241148661163441948214088265446048285669 : Int) * 1000000000000000000000) * (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) = (25015975400427301139477436403306558073575243638293274965430557837217304233285946390057410939945063222713802515393914041737481946962650775964599924758143575336960113131492139 : Int) * 1000000000000000000000 * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G020082P01AtanSeries.lo) = N3.frac (25015975400427301139477436403306558073575243638293274965430557837217304233285946390057410939945063222713802515393914041737481946962650775964599924758143575336960113131492139) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt17 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt18 : ((244978663126864154174 : Int) * ((495 * 2 ^ 520 : Nat) : Int) + (-153916401753930086991539800900792906802397461322130908225279186915727548392156722558649988964946955064348632433365936820235267755648641314071026293880471534619 : Int) * 1000000000000000000000) * (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) = (25015975400575384018236399524315571735792133513048400212292923839718257816180284900665393636688692495000088153614393995858083847030321947045326296106089407564402296054246613 : Int) * 1000000000000000000000 * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G020082P01AtanSeries.hi) = N3.frac (25015975400575384018236399524315571735792133513048400212292923839718257816180284900665393636688692495000088153614393995858083847030321947045326296106089407564402296054246613) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G020082P01AtanShifted.lo = N3.frac (25015975400427301139477436403306558073575243638293274965430557837217304233285946390057410939945063222713802515393914041737481946962650775964599924758143575336960113131492139) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01f2bf99efffca2f
  have hBridge21 : q11EdgeS003G020082P01AtanShifted.hi = N3.frac (25015975400575384018236399524315571735792133513048400212292923839718257816180284900665393636688692495000088153614393995858083847030321947045326296106089407564402296054246613) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d037d25ded209b53
  have hInt22 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt23 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt24 : (25015975400427301139477436403306558073575243638293274965430557837217304233285946390057410939945063222713802515393914041737481946962650775964599924758143575336960113131492139 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) = (25015975400427301139477436403306558073575243638293274965430557837217304233285946390057410939945063222713802515393914041737481946962650775964599924758143575336960113131492139 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G020082P01AtanSeries.lo) = q11EdgeS003G020082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt27 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt28 : (25015975400575384018236399524315571735792133513048400212292923839718257816180284900665393636688692495000088153614393995858083847030321947045326296106089407564402296054246613 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) = (25015975400575384018236399524315571735792133513048400212292923839718257816180284900665393636688692495000088153614393995858083847030321947045326296106089407564402296054246613 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G020082P01AtanSeries.hi) = q11EdgeS003G020082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G020082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_43468fe129e29d8d : q11EdgeS003G020082P01AtanPositive.lo = N3.frac (229504606780309197629818200781897598120575260046643100423836552277563249372662590402725880513859520158699657187021354294364215223955745035450319549812756132473893525178127147) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a23dc971d66533b2 : q11EdgeS003G020082P01AtanPositive.hi = N3.frac (229504606780457280509387328078360906895620414371363056460872537186459861490954043526937656325213306383319552173092495527379661578344987324105827192155808599482034518679252181) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P01AtanPositive_exact : atanP q11EdgeS003G020082P01AtanMagnitude = q11EdgeS003G020082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G020082P01AtanMagnitude q11EdgeS003G020082P01AtanReduced q11EdgeS003G020082P01AtanShifted q11EdgeS003G020082P01AtanPositive
    q11EdgeS003G020082P01AtanReduced_exact q11EdgeS003G020082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P01AtanMagnitude = N3.frac (1263429951792676172447) (196623524862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (196623524862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196623524862499999999 rfl
  have hInt7 : (1 : Int) * 196623524862500000000 < (1263429951792676172447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1066806426930176172446 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G020082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G020082P01AtanShifted.lo = N3.frac (25015975400427301139477436403306558073575243638293274965430557837217304233285946390057410939945063222713802515393914041737481946962650775964599924758143575336960113131492139) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01f2bf99efffca2f
  have hBridge24 : q11EdgeS003G020082P01AtanShifted.hi = N3.frac (25015975400575384018236399524315571735792133513048400212292923839718257816180284900665393636688692495000088153614393995858083847030321947045326296106089407564402296054246613) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d037d25ded209b53
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt32 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt33 : ((157079632679489661923 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) - (25015975400575384018236399524315571735792133513048400212292923839718257816180284900665393636688692495000088153614393995858083847030321947045326296106089407564402296054246613 : Int) * 100000000000000000000) * (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) = (229504606780309197629818200781897598120575260046643100423836552277563249372662590402725880513859520158699657187021354294364215223955745035450319549812756132473893525178127147 : Int) * 100000000000000000000 * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082P01AtanShifted.hi) = N3.frac (229504606780309197629818200781897598120575260046643100423836552277563249372662590402725880513859520158699657187021354294364215223955745035450319549812756132473893525178127147) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt42 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt43 : ((314159265358979323847 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) - (25015975400427301139477436403306558073575243638293274965430557837217304233285946390057410939945063222713802515393914041737481946962650775964599924758143575336960113131492139 : Int) * 200000000000000000000) * (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) = (229504606780457280509387328078360906895620414371363056460872537186459861490954043526937656325213306383319552173092495527379661578344987324105827192155808599482034518679252181 : Int) * 200000000000000000000 * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082P01AtanShifted.lo) = N3.frac (229504606780457280509387328078360906895620414371363056460872537186459861490954043526937656325213306383319552173092495527379661578344987324105827192155808599482034518679252181) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G020082P01AtanPositive.lo = N3.frac (229504606780309197629818200781897598120575260046643100423836552277563249372662590402725880513859520158699657187021354294364215223955745035450319549812756132473893525178127147) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43468fe129e29d8d
  have hBridge46 : q11EdgeS003G020082P01AtanPositive.hi = N3.frac (229504606780457280509387328078360906895620414371363056460872537186459861490954043526937656325213306383319552173092495527379661578344987324105827192155808599482034518679252181) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a23dc971d66533b2
  have hInt47 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt48 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt49 : (229504606780309197629818200781897598120575260046643100423836552277563249372662590402725880513859520158699657187021354294364215223955745035450319549812756132473893525178127147 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) = (229504606780309197629818200781897598120575260046643100423836552277563249372662590402725880513859520158699657187021354294364215223955745035450319549812756132473893525178127147 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082P01AtanShifted.hi) = q11EdgeS003G020082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt52 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt53 : (229504606780457280509387328078360906895620414371363056460872537186459861490954043526937656325213306383319552173092495527379661578344987324105827192155808599482034518679252181 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) = (229504606780457280509387328078360906895620414371363056460872537186459861490954043526937656325213306383319552173092495527379661578344987324105827192155808599482034518679252181 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082P01AtanShifted.lo) = q11EdgeS003G020082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G020082P01AtanValue_exact : atanI q11EdgeS003G020082P01AtanArgument = q11EdgeS003G020082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G020082P01AtanArgument q11EdgeS003G020082P01AtanMagnitude q11EdgeS003G020082P01AtanPositive q11EdgeS003G020082P01AtanValue
    q11EdgeS003G020082P01AtanMagnitude_exact q11EdgeS003G020082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P01AtanArgument = N3.frac (1263429951792676172447) (196623524862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (196623524862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196623524862499999999 rfl
  have hInt7 : (0 : Int) * 196623524862500000000 ≤ (1263429951792676172447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1263429951792676172447 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G020082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082P01AtanPositive.lo = N3.frac (229504606780309197629818200781897598120575260046643100423836552277563249372662590402725880513859520158699657187021354294364215223955745035450319549812756132473893525178127147) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43468fe129e29d8d
  have hBridge10 : q11EdgeS003G020082P01AtanPositive.hi = N3.frac (229504606780457280509387328078360906895620414371363056460872537186459861490954043526937656325213306383319552173092495527379661578344987324105827192155808599482034518679252181) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a23dc971d66533b2
  have hInt11 : 0 < ((47206878662109375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt12 : (1557357085319 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) ≤ (229504606780309197629818200781897598120575260046643100423836552277563249372662590402725880513859520158699657187021354294364215223955745035450319549812756132473893525178127147 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 34180387767456936941105775335421285276040135205002136754458150141066361043114412940911020604560145572420678061442900718472922981265593325727022041735235693109419749064835072 rfl
  have hInt13 : (229504606780309197629818200781897598120575260046643100423836552277563249372662590402725880513859520158699657187021354294364215223955745035450319549812756132473893525178127147 : Int) * 1099511627776 < ((1557357085319 : Int)+1) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 127852447323402085624547114657544872758683646074129570324964772579692261878916977525810848965572110206548212802871322796483331217755733630412740073938876306890580250935164927 rfl
  have hBridge14 : (rdn q11EdgeS003G020082P01AtanPositive.lo) = N3.frac (1557357085319) 1099511627776 := root129_rdn_cert (1557357085319 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((47206878662109375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt16 : ((1557357085321 : Int)-1) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) < (229504606780457280509387328078360906895620414371363056460872537186459861490954043526937656325213306383319552173092495527379661578344987324105827192155808599482034518679252181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 34966400637406441625579644451257366715281291558464339143320281694630826711573361763373745086974192802713131247933811269237419885117132709804900530754764101245243169708179455 rfl
  have hInt17 : (229504606780457280509387328078360906895620414371363056460872537186459861490954043526937656325213306383319552173092495527379661578344987324105827192155808599482034518679252181 : Int) * 1099511627776 ≤ (1557357085321 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 127066434453452580940073245541708791319442489720667367936102641026127796210458028703348124483158062976255759616380412245718834313904194246334861584919347898754756830291820544 rfl
  have hBridge18 : (rup q11EdgeS003G020082P01AtanPositive.hi) = N3.frac (1557357085321) 1099511627776 := root129_rup_cert (1557357085321 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G020082P01AtanValue.lo = N3.frac (1557357085319) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G020082P01AtanValue.hi = N3.frac (1557357085321) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1557357085319 : Int) * 1099511627776 = (1557357085319 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G020082P01AtanPositive.lo) = q11EdgeS003G020082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1557357085321 : Int) * 1099511627776 = (1557357085321 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G020082P01AtanPositive.hi) = q11EdgeS003G020082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G020082P01 : EV := ⟨⟨((-179899348137 : Rat) / 1099511627776), ((-179899348133 : Rat) / 1099511627776)⟩, ⟨((1532944139711 : Rat) / 2199023255552), ((1532944139713 : Rat) / 2199023255552)⟩, ⟨((1557357085319 : Rat) / 1099511627776), ((1557357085321 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G020082P01AtU_exact : edge q11EdgeS003G020082P01U q11EdgeS003G020082Y = q11EdgeS003G020082P01 := by
  refine q11Edge082_exact q11EdgeS003G020082P01U q11EdgeS003G020082Y q11EdgeS003G020082P01LogArgument q11EdgeS003G020082P01AtanArgument q11EdgeS003G020082P01LogValue q11EdgeS003G020082P01AtanValue q11EdgeS003G020082P01
    q11EdgeS003G020082P01LogArgument_exact q11EdgeS003G020082P01AtanArgument_exact q11EdgeS003G020082P01LogValue_exact q11EdgeS003G020082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P01U = N3.frac (1263429951792676172447) (636795598262231202500) := rfl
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
  have hInt17 : 0 < (636795598262231202500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 636795598262231202499 rfl
  have hInt18 : (0 : Int) * 636795598262231202500 ≤ (1263429951792676172447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1263429951792676172447 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G020082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254718239304892481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254718239304892480 rfl
  have hInt22 : (0 : Int) * 254718239304892481 ≤ (78649409945000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78649409945000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G020082P01LogValue.lo = N3.frac (1532944139711) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G020082P01LogValue.hi = N3.frac (1532944139713) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1532944139711 : Int) * (2199023255552 : Int) = (1532944139711 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P01LogValue.lo) = N3.frac (1532944139711) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1532944139713 : Int) * (2199023255552 : Int) = (1532944139713 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P01LogValue.hi) = N3.frac (1532944139713) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G020082P01AtanValue.lo = N3.frac (1557357085319) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G020082P01AtanValue.hi = N3.frac (1557357085321) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1532944139711 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-666079115841 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P01LogValue.lo) - (1 : Rat)) = N3.frac (-666079115841) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (636795598262231202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1400328329611795172724865761280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1263429951792676172447 : Int) * (-666079115841 : Int) * (1400328329611795172724865761280000 : Int) = (-841544305217102997882725805432927 : Int) * 636795598262231202500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P01LogValue.lo) - (1 : Rat))) = N3.frac (-841544305217102997882725805432927) (1400328329611795172724865761280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (78649409945000000 : Int) * (1557357085319 : Int) * (4376026030036859914765205504 : Int) = (1913831497406318314022734375 : Int) * 254718239304892481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G020082Y * q11EdgeS003G020082P01AtanValue.lo) = N3.frac (1913831497406318314022734375) (4376026030036859914765205504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1400328329611795172724865761280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1400328329611795172724865761280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-841544305217102997882725805432927 : Int) * 4376026030036859914765205504 + (1913831497406318314022734375 : Int) * 1400328329611795172724865761280000) * (1400328329611795172724865761280000 : Int) = (-229118226047081137395450805432927 : Int) * 1400328329611795172724865761280000 * 4376026030036859914765205504 := rfl
  have hBridge57 : ((q11EdgeS003G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P01AtanValue.lo)) = N3.frac (-229118226047081137395450805432927) (1400328329611795172724865761280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1532944139713 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-666079115839 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P01LogValue.hi) - (1 : Rat)) = N3.frac (-666079115839) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (636795598262231202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1400328329611795172724865761280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1263429951792676172447 : Int) * (-666079115839 : Int) * (1400328329611795172724865761280000 : Int) = (-841544305214576137979140453088033 : Int) * 636795598262231202500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P01LogValue.hi) - (1 : Rat))) = N3.frac (-841544305214576137979140453088033) (1400328329611795172724865761280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (78649409945000000 : Int) * (1557357085321 : Int) * (4376026030036859914765205504 : Int) = (1913831497408776108083515625 : Int) * 254718239304892481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G020082Y * q11EdgeS003G020082P01AtanValue.hi) = N3.frac (1913831497408776108083515625) (4376026030036859914765205504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1400328329611795172724865761280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1400328329611795172724865761280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-841544305214576137979140453088033 : Int) * 4376026030036859914765205504 + (1913831497408776108083515625 : Int) * 1400328329611795172724865761280000) * (1400328329611795172724865761280000 : Int) = (-229118226043767783392415453088033 : Int) * 1400328329611795172724865761280000 * 4376026030036859914765205504 := rfl
  have hBridge77 : ((q11EdgeS003G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P01AtanValue.hi)) = N3.frac (-229118226043767783392415453088033) (1400328329611795172724865761280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1400328329611795172724865761280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-179899348137 : Int) * 1400328329611795172724865761280000 ≤ (-229118226047081137395450805432927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 760322448349052406214424577179648 rfl
  have hInt80 : (-229118226047081137395450805432927 : Int) * 1099511627776 < ((-179899348137 : Int)+1) * 1400328329611795172724865761280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 640005881262742766510441184100351 rfl
  have hBridge81 : (rdn ((q11EdgeS003G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P01AtanValue.lo))) = N3.frac (-179899348137) 1099511627776 := root129_rdn_cert (-179899348137 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1400328329611795172724865761280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-179899348133 : Int)-1) * 1400328329611795172724865761280000 < (-229118226043767783392415453088033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202408712789192789647927795515391 rfl
  have hInt84 : (-229118226043767783392415453088033 : Int) * 1099511627776 ≤ (-179899348133 : Int) * 1400328329611795172724865761280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1197919616822602383076937965764608 rfl
  have hBridge85 : (rup ((q11EdgeS003G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P01AtanValue.hi))) = N3.frac (-179899348133) 1099511627776 := root129_rup_cert (-179899348133 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G020082P01.g.lo = N3.frac (-179899348137) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-179899348137 : Int) * 1099511627776 = (-179899348137 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P01AtanValue.lo))) = q11EdgeS003G020082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G020082P01.g.hi = N3.frac (-179899348133) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-179899348133 : Int) * 1099511627776 = (-179899348133 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P01AtanValue.hi))) = q11EdgeS003G020082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G020082P01.l.lo = N3.frac (1532944139711) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1532944139711 : Int) * 2199023255552 = (1532944139711 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P01LogValue.lo) = q11EdgeS003G020082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G020082P01.l.hi = N3.frac (1532944139713) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1532944139713 : Int) * 2199023255552 = (1532944139713 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P01LogValue.hi) = q11EdgeS003G020082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G020082P01.a.lo = N3.frac (1557357085319) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1557357085319 : Int) * 1099511627776 = (1557357085319 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G020082P01AtanValue.lo = q11EdgeS003G020082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G020082P01.a.hi = N3.frac (1557357085321) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1557357085321 : Int) * 1099511627776 = (1557357085321 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G020082P01AtanValue.hi = q11EdgeS003G020082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G020082P01_exact : edge (q11EdgeS003G020082X - pinnedEdge 1) q11EdgeS003G020082Y = q11EdgeS003G020082P01 := by
  rw [q11EdgeS003G020082P01U_exact]
  exact q11EdgeS003G020082P01AtU_exact

end Li2Lean.P0.Q11Data
end
