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
def q11EdgeS003G020082P02U : Rat := ((2367661004019794544269 : Rat) / 1273591196524462405000)
def q11EdgeS003G020082P02LogArgument : Rat := ((5760461872073438179691342796134817400744361 : Rat) / 1622034535864611819557033574258384025000000)
def q11EdgeS003G020082P02AtanArgument : Rat := ((2367661004019794544269 : Rat) / 393247049725000000000)
theorem q11EdgeS003G020082P02U_exact : q11EdgeS003G020082X - pinnedEdge 2 = q11EdgeS003G020082P02U := by
  have hBridge1 : q11EdgeS003G020082X = N3.frac (3004456602282025746769) (1273591196524462405000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004456602282025746769 : Int) * 32 - (16 : Int) * 1273591196524462405000) * (1273591196524462405000 : Int) = (2367661004019794544269 : Int) * 1273591196524462405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G020082X - pinnedEdge 2) = N3.frac (2367661004019794544269) (1273591196524462405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G020082P02U = N3.frac (2367661004019794544269) (1273591196524462405000) := rfl
  have hInt9 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2367661004019794544269 : Int) * 1273591196524462405000 = (2367661004019794544269 : Int) * 1273591196524462405000 := rfl
  have hBridge12 : (q11EdgeS003G020082X - pinnedEdge 2) = q11EdgeS003G020082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G020082P02LogArgument_exact : q11EdgeS003G020082P02U ^ 2 + q11EdgeS003G020082Y ^ 2 = q11EdgeS003G020082P02LogArgument := by
  have hBridge1 : q11EdgeS003G020082P02U = N3.frac (2367661004019794544269) (1273591196524462405000) := rfl
  have hInt2 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2367661004019794544269 : Int) * (2367661004019794544269 : Int) * (1622034535864611819557033574258384025000000 : Int) = (5605818629956021557115717796134817400744361 : Int) * 1273591196524462405000 * 1273591196524462405000 := rfl
  have hBridge6 : (q11EdgeS003G020082P02U * q11EdgeS003G020082P02U) = N3.frac (5605818629956021557115717796134817400744361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P02U ^ 2) = (q11EdgeS003G020082P02U * q11EdgeS003G020082P02U) := pow_two q11EdgeS003G020082P02U
  have hBridge8 : (q11EdgeS003G020082P02U ^ 2) = N3.frac (5605818629956021557115717796134817400744361) (1622034535864611819557033574258384025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5605818629956021557115717796134817400744361 : Int) * 64881381434584472782281342970335361 + (6185729684696664903025000000000000 : Int) * 1622034535864611819557033574258384025000000) * (1622034535864611819557033574258384025000000 : Int) = (5760461872073438179691342796134817400744361 : Int) * 1622034535864611819557033574258384025000000 * 64881381434584472782281342970335361 := rfl
  have hBridge21 : ((q11EdgeS003G020082P02U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = N3.frac (5760461872073438179691342796134817400744361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G020082P02LogArgument = N3.frac (5760461872073438179691342796134817400744361) (1622034535864611819557033574258384025000000) := rfl
  have hInt23 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5760461872073438179691342796134817400744361 : Int) * 1622034535864611819557033574258384025000000 = (5760461872073438179691342796134817400744361 : Int) * 1622034535864611819557033574258384025000000 := rfl
  have hBridge26 : ((q11EdgeS003G020082P02U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = q11EdgeS003G020082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G020082P02AtanArgument_exact : q11EdgeS003G020082P02U / q11EdgeS003G020082Y = q11EdgeS003G020082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G020082P02U = N3.frac (2367661004019794544269) (1273591196524462405000) := rfl
  have hBridge2 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78649409945000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2367661004019794544269 : Int) * 254718239304892481 * (393247049725000000000 : Int) = (2367661004019794544269 : Int) * 1273591196524462405000 * (78649409945000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G020082P02U / q11EdgeS003G020082Y) = N3.frac (2367661004019794544269) (393247049725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G020082P02AtanArgument = N3.frac (2367661004019794544269) (393247049725000000000) := rfl
  have hInt10 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2367661004019794544269 : Int) * 393247049725000000000 = (2367661004019794544269 : Int) * 393247049725000000000 := rfl
  have hBridge13 : (q11EdgeS003G020082P02U / q11EdgeS003G020082Y) = q11EdgeS003G020082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G020082P02LogK : Int := 2
def q11EdgeS003G020082P02LogDown : Rat := ((976196047257 : Rat) / 1099511627776)
def q11EdgeS003G020082P02LogUp : Rat := ((488098023629 : Rat) / 549755813888)
def q11EdgeS003G020082P02LogY : Rat := ((-123315580519 : Rat) / 2075707675033)
theorem q11EdgeS003G020082P02LogK_exact : logRed q11EdgeS003G020082P02LogArgument = q11EdgeS003G020082P02LogK := by
  have hBridge1 : q11EdgeS003G020082P02LogArgument = N3.frac (5760461872073438179691342796134817400744361) (1622034535864611819557033574258384025000000) := rfl
  have hInt2 : (1622034535864611819557033574258384025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (114750819584756064441970244232715212769241 : Int) * 5760461872073438179691342796134817400744361 + (-407523826645784305497590426860743367882461 : Int) * 1622034535864611819557033574258384025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G020082P02LogArgument.num = (5760461872073438179691342796134817400744361 : Int) ∧ q11EdgeS003G020082P02LogArgument.den = (1622034535864611819557033574258384025000000 : Nat) := N3.canonical hInt2 (114750819584756064441970244232715212769241) (-407523826645784305497590426860743367882461) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5760461872073438179691342796134817400744361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5760461872073438179691342796134817400744361 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5760461872073438179691342796134817400744361 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (5760461872073438179691342796134817400744361 : Int) * 1 * (6488138143458447278228134297033536100000000 : Int) = (5760461872073438179691342796134817400744361 : Int) * 1622034535864611819557033574258384025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G020082P02LogArgument / pow2z (2 : Int)) = N3.frac (5760461872073438179691342796134817400744361) (6488138143458447278228134297033536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6488138143458447278228134297033536100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6488138143458447278228134297033536099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5760461872073438179691342796134817400744361 : Int) * 3 ≤ (4 : Int) * 6488138143458447278228134297033536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8671166957613474573838508799729692197766917 rfl
  have hBridge42 : (q11EdgeS003G020082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6488138143458447278228134297033536100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6488138143458447278228134297033536099999999 rfl
  have hInt45 : (2 : Int) * 6488138143458447278228134297033536100000000 ≤ (5760461872073438179691342796134817400744361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4305109329303419982617759794337380002233083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G020082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G020082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G020082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5760461872073438179691342796134817400744361 : Int) - (Nat.log2 1622034535864611819557033574258384025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G020082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G020082P02LogDown_exact : rdn (q11EdgeS003G020082P02LogArgument / pow2z q11EdgeS003G020082P02LogK) = q11EdgeS003G020082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G020082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G020082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P02LogArgument = N3.frac (5760461872073438179691342796134817400744361) (1622034535864611819557033574258384025000000) := rfl
  have hInt10 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6488138143458447278228134297033536100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5760461872073438179691342796134817400744361 : Int) * 1 * (6488138143458447278228134297033536100000000 : Int) = (5760461872073438179691342796134817400744361 : Int) * 1622034535864611819557033574258384025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P02LogArgument / pow2z q11EdgeS003G020082P02LogK) = N3.frac (5760461872073438179691342796134817400744361) (6488138143458447278228134297033536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6488138143458447278228134297033536100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (976196047257 : Int) * 6488138143458447278228134297033536100000000 ≤ (5760461872073438179691342796134817400744361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3543644532299887579512119851546199462971136 rfl
  have hInt18 : (5760461872073438179691342796134817400744361 : Int) * 1099511627776 < ((976196047257 : Int)+1) * 6488138143458447278228134297033536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2944493611158559698716014445487336637028863 rfl
  have hBridge19 : (rdn (q11EdgeS003G020082P02LogArgument / pow2z q11EdgeS003G020082P02LogK)) = N3.frac (976196047257) 1099511627776 := root129_rdn_cert (976196047257 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082P02LogDown = N3.frac (976196047257) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (976196047257 : Int) * 1099511627776 = (976196047257 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G020082P02LogArgument / pow2z q11EdgeS003G020082P02LogK)) = q11EdgeS003G020082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082P02LogUp_exact : rup (q11EdgeS003G020082P02LogArgument / pow2z q11EdgeS003G020082P02LogK) = q11EdgeS003G020082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G020082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G020082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P02LogArgument = N3.frac (5760461872073438179691342796134817400744361) (1622034535864611819557033574258384025000000) := rfl
  have hInt10 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6488138143458447278228134297033536100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5760461872073438179691342796134817400744361 : Int) * 1 * (6488138143458447278228134297033536100000000 : Int) = (5760461872073438179691342796134817400744361 : Int) * 1622034535864611819557033574258384025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P02LogArgument / pow2z q11EdgeS003G020082P02LogK) = N3.frac (5760461872073438179691342796134817400744361) (6488138143458447278228134297033536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6488138143458447278228134297033536100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((976196047258 : Int)-1) * 6488138143458447278228134297033536100000000 < (5760461872073438179691342796134817400744361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3543644532299887579512119851546199462971135 rfl
  have hInt18 : (5760461872073438179691342796134817400744361 : Int) * 1099511627776 ≤ (976196047258 : Int) * 6488138143458447278228134297033536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2944493611158559698716014445487336637028864 rfl
  have hBridge19 : (rup (q11EdgeS003G020082P02LogArgument / pow2z q11EdgeS003G020082P02LogK)) = N3.frac (976196047258) 1099511627776 := root129_rup_cert (976196047258 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082P02LogUp = N3.frac (488098023629) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (976196047258 : Int) * 549755813888 = (488098023629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G020082P02LogArgument / pow2z q11EdgeS003G020082P02LogK)) = q11EdgeS003G020082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082P02LogY_exact : logCoordinate q11EdgeS003G020082P02LogDown = q11EdgeS003G020082P02LogY := by
  have hBridge1 : q11EdgeS003G020082P02LogDown = N3.frac (976196047257) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((976196047257 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-123315580519 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G020082P02LogDown - (1 : Rat)) = N3.frac (-123315580519) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((976196047257 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2075707675033 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G020082P02LogDown + (1 : Rat)) = N3.frac (2075707675033) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-123315580519 : Int) * 1099511627776 * (2075707675033 : Int) = (-123315580519 : Int) * 1099511627776 * (2075707675033 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G020082P02LogDown - (1 : Rat)) / (q11EdgeS003G020082P02LogDown + (1 : Rat))) = N3.frac (-123315580519) (2075707675033) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G020082P02LogDown = ((q11EdgeS003G020082P02LogDown - (1 : Rat)) / (q11EdgeS003G020082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G020082P02LogDown = N3.frac (-123315580519) (2075707675033) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G020082P02LogY = N3.frac (-123315580519) (2075707675033) := rfl
  have hInt23 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-123315580519 : Int) * 2075707675033 = (-123315580519 : Int) * 2075707675033 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G020082P02LogDown = q11EdgeS003G020082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G020082P02LogH0 : Rat := ((5150825886730429061510998661288053272216988880779924059962090619367543032884318339071859641749782528401321150344613154478086572 : Rat) / 5144760360998603169180061113595507841832856929816094651240932877758786528409124996683126843845876938631602140644739405445065785)
def q11EdgeS003G020082P02LogH1 : Rat := ((398871077150623014533788919435288579639999151559674140408528298898430465987078704518019366144853157667 : Rat) / 1194078196032719467419952207766607034327217576907458456835342853086997015344967778500161212851089205065)
def q11EdgeS003G020082P02LogH2 : Rat := ((55568269647022969608313386538960587166171633910128155599050517518236180772192 : Rat) / 277140748682801620583020630900196464090025355885242264528991445111910418762585)
def q11EdgeS003G020082P02LogH3 : Rat := ((1842866788058613253333832252518404586292724152088335 : Rat) / 12864650713102743163198496232614648452101667640543253)
def q11EdgeS003G020082P02LogH4 : Rat := ((47531046465688567397846228 : Rat) / 426547672866899330823557811)
def q11EdgeS003G020082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082P02LogP1 : Rat := ((15206732398737972309361 : Rat) / 4308562352190902331551089)
def q11EdgeS003G020082P02LogP2 : Rat := ((231244710246827125255718197884739607488228321 : Rat) / 18563709542716801101296531360194297910680617085921)
def q11EdgeS003G020082P02LogP3 : Rat := ((3516476427347200815179700268479944025148679486010076300670813612881 : Rat) / 79982900052756600456860210938007637544018861727342644885711816771114117969)
def q11EdgeS003G020082P02LogP4 : Rat := ((53474116017139034060708090785160448171792887116178399897533312999338788933986587426479041 : Rat) / 344611311986354824652222859384302174409009401704894215536895484296391635020192721067867593896418241)
def q11EdgeS003G020082P02LogP5 : Rat := ((813166572531701289409601355385422232069824865901802611034539468348568139022089009851337309145988581687834602801 : Rat) / 1484779324963521838147203784587448150601113111058035974384107612628798420897294371337121744255664340153420531210603003014449)
def q11EdgeS003G020082P02LogP6 : Rat := ((12365606464088533293149747932132036957805856105329587183112299047063805389370062978217869349406935550215108757196936543826460129120161 : Rat) / 6397264300849251800145268022631925163304452231334152444255260213940685046968178723419035147395832824348944872206819764588368205739426339108848684961)
theorem q11EdgeS003G020082P02LogH6_exact : hsum (q11EdgeS003G020082P02LogY ^ 2) 6 0 = q11EdgeS003G020082P02LogH6 := by
  have hBridge1 : q11EdgeS003G020082P02LogY = N3.frac (-123315580519) (2075707675033) := rfl
  have hInt2 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-123315580519 : Int) * (-123315580519 : Int) * (4308562352190902331551089 : Int) = (15206732398737972309361 : Int) * 2075707675033 * 2075707675033 := rfl
  have hBridge6 : (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) = N3.frac (15206732398737972309361) (4308562352190902331551089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P02LogY ^ 2) = (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) := pow_two q11EdgeS003G020082P02LogY
  have hBridge8 : (q11EdgeS003G020082P02LogY ^ 2) = N3.frac (15206732398737972309361) (4308562352190902331551089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G020082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G020082P02LogH5_exact : hsum (q11EdgeS003G020082P02LogY ^ 2) 5 1 = q11EdgeS003G020082P02LogH5 := by
  have hBridge1 : q11EdgeS003G020082P02LogY = N3.frac (-123315580519) (2075707675033) := rfl
  have hInt2 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-123315580519 : Int) * (-123315580519 : Int) * (4308562352190902331551089 : Int) = (15206732398737972309361 : Int) * 2075707675033 * 2075707675033 := rfl
  have hBridge6 : (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) = N3.frac (15206732398737972309361) (4308562352190902331551089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P02LogY ^ 2) = (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) := pow_two q11EdgeS003G020082P02LogY
  have hBridge8 : (q11EdgeS003G020082P02LogY ^ 2) = N3.frac (15206732398737972309361) (4308562352190902331551089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15206732398737972309361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4308562352190902331551089 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G020082P02LogY ^ 2) * q11EdgeS003G020082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082P02LogY ^ 2) * q11EdgeS003G020082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082P02LogY ^ 2) * q11EdgeS003G020082P02LogH6)) = q11EdgeS003G020082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P02LogY ^ 2) 5 0 q11EdgeS003G020082P02LogH6 q11EdgeS003G020082P02LogH5 q11EdgeS003G020082P02LogH6_exact hBridge32
theorem q11EdgeS003G020082P02LogH4_exact : hsum (q11EdgeS003G020082P02LogY ^ 2) 4 2 = q11EdgeS003G020082P02LogH4 := by
  have hBridge1 : q11EdgeS003G020082P02LogY = N3.frac (-123315580519) (2075707675033) := rfl
  have hInt2 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-123315580519 : Int) * (-123315580519 : Int) * (4308562352190902331551089 : Int) = (15206732398737972309361 : Int) * 2075707675033 * 2075707675033 := rfl
  have hBridge6 : (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) = N3.frac (15206732398737972309361) (4308562352190902331551089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P02LogY ^ 2) = (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) := pow_two q11EdgeS003G020082P02LogY
  have hBridge8 : (q11EdgeS003G020082P02LogY ^ 2) = N3.frac (15206732398737972309361) (4308562352190902331551089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P02LogH4 = N3.frac (47531046465688567397846228) (426547672866899330823557811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47394185874099925647061979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15206732398737972309361 : Int) * (1 : Int) * (47394185874099925647061979 : Int) = (15206732398737972309361 : Int) * 4308562352190902331551089 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G020082P02LogY ^ 2) * q11EdgeS003G020082P02LogH5) = N3.frac (15206732398737972309361) (47394185874099925647061979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47394185874099925647061979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (426547672866899330823557811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47394185874099925647061979 + (15206732398737972309361 : Int) * 9) * (426547672866899330823557811 : Int) = (47531046465688567397846228 : Int) * 9 * 47394185874099925647061979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082P02LogY ^ 2) * q11EdgeS003G020082P02LogH5)) = N3.frac (47531046465688567397846228) (426547672866899330823557811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (426547672866899330823557811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (426547672866899330823557811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47531046465688567397846228 : Int) * 426547672866899330823557811 = (47531046465688567397846228 : Int) * 426547672866899330823557811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082P02LogY ^ 2) * q11EdgeS003G020082P02LogH5)) = q11EdgeS003G020082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P02LogY ^ 2) 4 1 q11EdgeS003G020082P02LogH5 q11EdgeS003G020082P02LogH4 q11EdgeS003G020082P02LogH5_exact hBridge32
theorem q11EdgeS003G020082P02LogH3_exact : hsum (q11EdgeS003G020082P02LogY ^ 2) 3 3 = q11EdgeS003G020082P02LogH3 := by
  have hBridge1 : q11EdgeS003G020082P02LogY = N3.frac (-123315580519) (2075707675033) := rfl
  have hInt2 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-123315580519 : Int) * (-123315580519 : Int) * (4308562352190902331551089 : Int) = (15206732398737972309361 : Int) * 2075707675033 * 2075707675033 := rfl
  have hBridge6 : (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) = N3.frac (15206732398737972309361) (4308562352190902331551089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P02LogY ^ 2) = (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) := pow_two q11EdgeS003G020082P02LogY
  have hBridge8 : (q11EdgeS003G020082P02LogY ^ 2) = N3.frac (15206732398737972309361) (4308562352190902331551089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P02LogH3 = N3.frac (1842866788058613253333832252518404586292724152088335) (12864650713102743163198496232614648452101667640543253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P02LogH4 = N3.frac (47531046465688567397846228) (426547672866899330823557811) := rfl
  have hInt19 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (426547672866899330823557811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1837807244728963309028356604659235493157381091506179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15206732398737972309361 : Int) * (47531046465688567397846228 : Int) * (1837807244728963309028356604659235493157381091506179 : Int) = (722791904235706329353663979881299019334722940308 : Int) * 4308562352190902331551089 * 426547672866899330823557811 := rfl
  have hBridge23 : ((q11EdgeS003G020082P02LogY ^ 2) * q11EdgeS003G020082P02LogH4) = N3.frac (722791904235706329353663979881299019334722940308) (1837807244728963309028356604659235493157381091506179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1837807244728963309028356604659235493157381091506179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12864650713102743163198496232614648452101667640543253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1837807244728963309028356604659235493157381091506179 + (722791904235706329353663979881299019334722940308 : Int) * 7) * (12864650713102743163198496232614648452101667640543253 : Int) = (1842866788058613253333832252518404586292724152088335 : Int) * 7 * 1837807244728963309028356604659235493157381091506179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082P02LogY ^ 2) * q11EdgeS003G020082P02LogH4)) = N3.frac (1842866788058613253333832252518404586292724152088335) (12864650713102743163198496232614648452101667640543253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12864650713102743163198496232614648452101667640543253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12864650713102743163198496232614648452101667640543253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1842866788058613253333832252518404586292724152088335 : Int) * 12864650713102743163198496232614648452101667640543253 = (1842866788058613253333832252518404586292724152088335 : Int) * 12864650713102743163198496232614648452101667640543253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082P02LogY ^ 2) * q11EdgeS003G020082P02LogH4)) = q11EdgeS003G020082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P02LogY ^ 2) 3 2 q11EdgeS003G020082P02LogH4 q11EdgeS003G020082P02LogH3 q11EdgeS003G020082P02LogH4_exact hBridge32
theorem q11EdgeS003G020082P02LogH2_exact : hsum (q11EdgeS003G020082P02LogY ^ 2) 2 4 = q11EdgeS003G020082P02LogH2 := by
  have hBridge1 : q11EdgeS003G020082P02LogY = N3.frac (-123315580519) (2075707675033) := rfl
  have hInt2 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-123315580519 : Int) * (-123315580519 : Int) * (4308562352190902331551089 : Int) = (15206732398737972309361 : Int) * 2075707675033 * 2075707675033 := rfl
  have hBridge6 : (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) = N3.frac (15206732398737972309361) (4308562352190902331551089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P02LogY ^ 2) = (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) := pow_two q11EdgeS003G020082P02LogY
  have hBridge8 : (q11EdgeS003G020082P02LogY ^ 2) = N3.frac (15206732398737972309361) (4308562352190902331551089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P02LogH2 = N3.frac (55568269647022969608313386538960587166171633910128155599050517518236180772192) (277140748682801620583020630900196464090025355885242264528991445111910418762585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P02LogH3 = N3.frac (1842866788058613253333832252518404586292724152088335) (12864650713102743163198496232614648452101667640543253) := rfl
  have hInt19 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12864650713102743163198496232614648452101667640543253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55428149736560324116604126180039292818005071177048452905798289022382083752517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15206732398737972309361 : Int) * (1842866788058613253333832252518404586292724152088335 : Int) * (55428149736560324116604126180039292818005071177048452905798289022382083752517 : Int) = (28023982092529098341852071784258869633312546615940538650445699170819403935 : Int) * 4308562352190902331551089 * 12864650713102743163198496232614648452101667640543253 := rfl
  have hBridge23 : ((q11EdgeS003G020082P02LogY ^ 2) * q11EdgeS003G020082P02LogH3) = N3.frac (28023982092529098341852071784258869633312546615940538650445699170819403935) (55428149736560324116604126180039292818005071177048452905798289022382083752517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55428149736560324116604126180039292818005071177048452905798289022382083752517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (277140748682801620583020630900196464090025355885242264528991445111910418762585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55428149736560324116604126180039292818005071177048452905798289022382083752517 + (28023982092529098341852071784258869633312546615940538650445699170819403935 : Int) * 5) * (277140748682801620583020630900196464090025355885242264528991445111910418762585 : Int) = (55568269647022969608313386538960587166171633910128155599050517518236180772192 : Int) * 5 * 55428149736560324116604126180039292818005071177048452905798289022382083752517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082P02LogY ^ 2) * q11EdgeS003G020082P02LogH3)) = N3.frac (55568269647022969608313386538960587166171633910128155599050517518236180772192) (277140748682801620583020630900196464090025355885242264528991445111910418762585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (277140748682801620583020630900196464090025355885242264528991445111910418762585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (277140748682801620583020630900196464090025355885242264528991445111910418762585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55568269647022969608313386538960587166171633910128155599050517518236180772192 : Int) * 277140748682801620583020630900196464090025355885242264528991445111910418762585 = (55568269647022969608313386538960587166171633910128155599050517518236180772192 : Int) * 277140748682801620583020630900196464090025355885242264528991445111910418762585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082P02LogY ^ 2) * q11EdgeS003G020082P02LogH3)) = q11EdgeS003G020082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P02LogY ^ 2) 2 3 q11EdgeS003G020082P02LogH3 q11EdgeS003G020082P02LogH2 q11EdgeS003G020082P02LogH3_exact hBridge32
theorem q11EdgeS003G020082P02LogH1_exact : hsum (q11EdgeS003G020082P02LogY ^ 2) 1 5 = q11EdgeS003G020082P02LogH1 := by
  have hBridge1 : q11EdgeS003G020082P02LogY = N3.frac (-123315580519) (2075707675033) := rfl
  have hInt2 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-123315580519 : Int) * (-123315580519 : Int) * (4308562352190902331551089 : Int) = (15206732398737972309361 : Int) * 2075707675033 * 2075707675033 := rfl
  have hBridge6 : (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) = N3.frac (15206732398737972309361) (4308562352190902331551089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P02LogY ^ 2) = (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) := pow_two q11EdgeS003G020082P02LogY
  have hBridge8 : (q11EdgeS003G020082P02LogY ^ 2) = N3.frac (15206732398737972309361) (4308562352190902331551089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P02LogH1 = N3.frac (398871077150623014533788919435288579639999151559674140408528298898430465987078704518019366144853157667) (1194078196032719467419952207766607034327217576907458456835342853086997015344967778500161212851089205065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P02LogH2 = N3.frac (55568269647022969608313386538960587166171633910128155599050517518236180772192) (277140748682801620583020630900196464090025355885242264528991445111910418762585) := rfl
  have hInt19 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (277140748682801620583020630900196464090025355885242264528991445111910418762585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1194078196032719467419952207766607034327217576907458456835342853086997015344967778500161212851089205065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15206732398737972309361 : Int) * (55568269647022969608313386538960587166171633910128155599050517518236180772192 : Int) * (1194078196032719467419952207766607034327217576907458456835342853086997015344967778500161212851089205065 : Int) = (845011806383192060471516846419568197593292590521321463414014536098127538756111684632295194490089312 : Int) * 4308562352190902331551089 * 277140748682801620583020630900196464090025355885242264528991445111910418762585 := rfl
  have hBridge23 : ((q11EdgeS003G020082P02LogY ^ 2) * q11EdgeS003G020082P02LogH2) = N3.frac (845011806383192060471516846419568197593292590521321463414014536098127538756111684632295194490089312) (1194078196032719467419952207766607034327217576907458456835342853086997015344967778500161212851089205065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1194078196032719467419952207766607034327217576907458456835342853086997015344967778500161212851089205065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1194078196032719467419952207766607034327217576907458456835342853086997015344967778500161212851089205065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1194078196032719467419952207766607034327217576907458456835342853086997015344967778500161212851089205065 + (845011806383192060471516846419568197593292590521321463414014536098127538756111684632295194490089312 : Int) * 3) * (1194078196032719467419952207766607034327217576907458456835342853086997015344967778500161212851089205065 : Int) = (398871077150623014533788919435288579639999151559674140408528298898430465987078704518019366144853157667 : Int) * 3 * 1194078196032719467419952207766607034327217576907458456835342853086997015344967778500161212851089205065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082P02LogY ^ 2) * q11EdgeS003G020082P02LogH2)) = N3.frac (398871077150623014533788919435288579639999151559674140408528298898430465987078704518019366144853157667) (1194078196032719467419952207766607034327217576907458456835342853086997015344967778500161212851089205065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1194078196032719467419952207766607034327217576907458456835342853086997015344967778500161212851089205065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1194078196032719467419952207766607034327217576907458456835342853086997015344967778500161212851089205065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (398871077150623014533788919435288579639999151559674140408528298898430465987078704518019366144853157667 : Int) * 1194078196032719467419952207766607034327217576907458456835342853086997015344967778500161212851089205065 = (398871077150623014533788919435288579639999151559674140408528298898430465987078704518019366144853157667 : Int) * 1194078196032719467419952207766607034327217576907458456835342853086997015344967778500161212851089205065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082P02LogY ^ 2) * q11EdgeS003G020082P02LogH2)) = q11EdgeS003G020082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P02LogY ^ 2) 1 4 q11EdgeS003G020082P02LogH2 q11EdgeS003G020082P02LogH1 q11EdgeS003G020082P02LogH2_exact hBridge32
theorem q11EdgeS003G020082P02LogH0_exact : hsum (q11EdgeS003G020082P02LogY ^ 2) 0 6 = q11EdgeS003G020082P02LogH0 := by
  have hBridge1 : q11EdgeS003G020082P02LogY = N3.frac (-123315580519) (2075707675033) := rfl
  have hInt2 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-123315580519 : Int) * (-123315580519 : Int) * (4308562352190902331551089 : Int) = (15206732398737972309361 : Int) * 2075707675033 * 2075707675033 := rfl
  have hBridge6 : (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) = N3.frac (15206732398737972309361) (4308562352190902331551089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P02LogY ^ 2) = (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) := pow_two q11EdgeS003G020082P02LogY
  have hBridge8 : (q11EdgeS003G020082P02LogY ^ 2) = N3.frac (15206732398737972309361) (4308562352190902331551089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P02LogH0 = N3.frac (5150825886730429061510998661288053272216988880779924059962090619367543032884318339071859641749782528401321150344613154478086572) (5144760360998603169180061113595507841832856929816094651240932877758786528409124996683126843845876938631602140644739405445065785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P02LogH1 = N3.frac (398871077150623014533788919435288579639999151559674140408528298898430465987078704518019366144853157667) (1194078196032719467419952207766607034327217576907458456835342853086997015344967778500161212851089205065) := rfl
  have hInt19 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1194078196032719467419952207766607034327217576907458456835342853086997015344967778500161212851089205065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5144760360998603169180061113595507841832856929816094651240932877758786528409124996683126843845876938631602140644739405445065785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15206732398737972309361 : Int) * (398871077150623014533788919435288579639999151559674140408528298898430465987078704518019366144853157667 : Int) * (5144760360998603169180061113595507841832856929816094651240932877758786528409124996683126843845876938631602140644739405445065785 : Int) = (6065525731825892330937547692545430384131950963829408721157741608756504475193342388732797903905589769719009699873749033020787 : Int) * 4308562352190902331551089 * 1194078196032719467419952207766607034327217576907458456835342853086997015344967778500161212851089205065 := rfl
  have hBridge23 : ((q11EdgeS003G020082P02LogY ^ 2) * q11EdgeS003G020082P02LogH1) = N3.frac (6065525731825892330937547692545430384131950963829408721157741608756504475193342388732797903905589769719009699873749033020787) (5144760360998603169180061113595507841832856929816094651240932877758786528409124996683126843845876938631602140644739405445065785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5144760360998603169180061113595507841832856929816094651240932877758786528409124996683126843845876938631602140644739405445065785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5144760360998603169180061113595507841832856929816094651240932877758786528409124996683126843845876938631602140644739405445065785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5144760360998603169180061113595507841832856929816094651240932877758786528409124996683126843845876938631602140644739405445065785 + (6065525731825892330937547692545430384131950963829408721157741608756504475193342388732797903905589769719009699873749033020787 : Int) * 1) * (5144760360998603169180061113595507841832856929816094651240932877758786528409124996683126843845876938631602140644739405445065785 : Int) = (5150825886730429061510998661288053272216988880779924059962090619367543032884318339071859641749782528401321150344613154478086572 : Int) * 1 * 5144760360998603169180061113595507841832856929816094651240932877758786528409124996683126843845876938631602140644739405445065785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082P02LogY ^ 2) * q11EdgeS003G020082P02LogH1)) = N3.frac (5150825886730429061510998661288053272216988880779924059962090619367543032884318339071859641749782528401321150344613154478086572) (5144760360998603169180061113595507841832856929816094651240932877758786528409124996683126843845876938631602140644739405445065785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5144760360998603169180061113595507841832856929816094651240932877758786528409124996683126843845876938631602140644739405445065785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5144760360998603169180061113595507841832856929816094651240932877758786528409124996683126843845876938631602140644739405445065785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5150825886730429061510998661288053272216988880779924059962090619367543032884318339071859641749782528401321150344613154478086572 : Int) * 5144760360998603169180061113595507841832856929816094651240932877758786528409124996683126843845876938631602140644739405445065785 = (5150825886730429061510998661288053272216988880779924059962090619367543032884318339071859641749782528401321150344613154478086572 : Int) * 5144760360998603169180061113595507841832856929816094651240932877758786528409124996683126843845876938631602140644739405445065785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082P02LogY ^ 2) * q11EdgeS003G020082P02LogH1)) = q11EdgeS003G020082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P02LogY ^ 2) 0 5 q11EdgeS003G020082P02LogH1 q11EdgeS003G020082P02LogH0 q11EdgeS003G020082P02LogH1_exact hBridge32
theorem q11EdgeS003G020082P02LogP0_exact : (q11EdgeS003G020082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G020082P02LogP0 := by
  have hBridge1 : q11EdgeS003G020082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G020082P02LogP1_exact : (q11EdgeS003G020082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G020082P02LogP1 := by
  have hBridge1 : q11EdgeS003G020082P02LogP1 = N3.frac (15206732398737972309361) (4308562352190902331551089) := rfl
  have hBridge2 : q11EdgeS003G020082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082P02LogY = N3.frac (-123315580519) (2075707675033) := rfl
  have hInt4 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-123315580519 : Int) * (-123315580519 : Int) * (4308562352190902331551089 : Int) = (15206732398737972309361 : Int) * 2075707675033 * 2075707675033 := rfl
  have hBridge8 : (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) = N3.frac (15206732398737972309361) (4308562352190902331551089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P02LogY ^ 2) = (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) := pow_two q11EdgeS003G020082P02LogY
  have hBridge10 : (q11EdgeS003G020082P02LogY ^ 2) = N3.frac (15206732398737972309361) (4308562352190902331551089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (15206732398737972309361 : Int) * (4308562352190902331551089 : Int) = (15206732398737972309361 : Int) * 1 * 4308562352190902331551089 := rfl
  have hBridge15 : (q11EdgeS003G020082P02LogP0 * (q11EdgeS003G020082P02LogY ^ 2)) = N3.frac (15206732398737972309361) (4308562352190902331551089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15206732398737972309361 : Int) * 4308562352190902331551089 = (15206732398737972309361 : Int) * 4308562352190902331551089 := rfl
  have hBridge19 : (q11EdgeS003G020082P02LogP0 * (q11EdgeS003G020082P02LogY ^ 2)) = q11EdgeS003G020082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P02LogY ^ 2) 0 q11EdgeS003G020082P02LogP0 q11EdgeS003G020082P02LogP1 q11EdgeS003G020082P02LogP0_exact hBridge19
theorem q11EdgeS003G020082P02LogP2_exact : (q11EdgeS003G020082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G020082P02LogP2 := by
  have hBridge1 : q11EdgeS003G020082P02LogP2 = N3.frac (231244710246827125255718197884739607488228321) (18563709542716801101296531360194297910680617085921) := rfl
  have hBridge2 : q11EdgeS003G020082P02LogP1 = N3.frac (15206732398737972309361) (4308562352190902331551089) := rfl
  have hBridge3 : q11EdgeS003G020082P02LogY = N3.frac (-123315580519) (2075707675033) := rfl
  have hInt4 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-123315580519 : Int) * (-123315580519 : Int) * (4308562352190902331551089 : Int) = (15206732398737972309361 : Int) * 2075707675033 * 2075707675033 := rfl
  have hBridge8 : (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) = N3.frac (15206732398737972309361) (4308562352190902331551089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P02LogY ^ 2) = (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) := pow_two q11EdgeS003G020082P02LogY
  have hBridge10 : (q11EdgeS003G020082P02LogY ^ 2) = N3.frac (15206732398737972309361) (4308562352190902331551089) := hBridge9.trans hBridge8
  have hInt11 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18563709542716801101296531360194297910680617085921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15206732398737972309361 : Int) * (15206732398737972309361 : Int) * (18563709542716801101296531360194297910680617085921 : Int) = (231244710246827125255718197884739607488228321 : Int) * 4308562352190902331551089 * 4308562352190902331551089 := rfl
  have hBridge15 : (q11EdgeS003G020082P02LogP1 * (q11EdgeS003G020082P02LogY ^ 2)) = N3.frac (231244710246827125255718197884739607488228321) (18563709542716801101296531360194297910680617085921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18563709542716801101296531360194297910680617085921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18563709542716801101296531360194297910680617085921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (231244710246827125255718197884739607488228321 : Int) * 18563709542716801101296531360194297910680617085921 = (231244710246827125255718197884739607488228321 : Int) * 18563709542716801101296531360194297910680617085921 := rfl
  have hBridge19 : (q11EdgeS003G020082P02LogP1 * (q11EdgeS003G020082P02LogY ^ 2)) = q11EdgeS003G020082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P02LogY ^ 2) 1 q11EdgeS003G020082P02LogP1 q11EdgeS003G020082P02LogP2 q11EdgeS003G020082P02LogP1_exact hBridge19
theorem q11EdgeS003G020082P02LogP3_exact : (q11EdgeS003G020082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G020082P02LogP3 := by
  have hBridge1 : q11EdgeS003G020082P02LogP3 = N3.frac (3516476427347200815179700268479944025148679486010076300670813612881) (79982900052756600456860210938007637544018861727342644885711816771114117969) := rfl
  have hBridge2 : q11EdgeS003G020082P02LogP2 = N3.frac (231244710246827125255718197884739607488228321) (18563709542716801101296531360194297910680617085921) := rfl
  have hBridge3 : q11EdgeS003G020082P02LogY = N3.frac (-123315580519) (2075707675033) := rfl
  have hInt4 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-123315580519 : Int) * (-123315580519 : Int) * (4308562352190902331551089 : Int) = (15206732398737972309361 : Int) * 2075707675033 * 2075707675033 := rfl
  have hBridge8 : (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) = N3.frac (15206732398737972309361) (4308562352190902331551089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P02LogY ^ 2) = (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) := pow_two q11EdgeS003G020082P02LogY
  have hBridge10 : (q11EdgeS003G020082P02LogY ^ 2) = N3.frac (15206732398737972309361) (4308562352190902331551089) := hBridge9.trans hBridge8
  have hInt11 : (18563709542716801101296531360194297910680617085921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79982900052756600456860210938007637544018861727342644885711816771114117969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231244710246827125255718197884739607488228321 : Int) * (15206732398737972309361 : Int) * (79982900052756600456860210938007637544018861727342644885711816771114117969 : Int) = (3516476427347200815179700268479944025148679486010076300670813612881 : Int) * 18563709542716801101296531360194297910680617085921 * 4308562352190902331551089 := rfl
  have hBridge15 : (q11EdgeS003G020082P02LogP2 * (q11EdgeS003G020082P02LogY ^ 2)) = N3.frac (3516476427347200815179700268479944025148679486010076300670813612881) (79982900052756600456860210938007637544018861727342644885711816771114117969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (79982900052756600456860210938007637544018861727342644885711816771114117969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (79982900052756600456860210938007637544018861727342644885711816771114117969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3516476427347200815179700268479944025148679486010076300670813612881 : Int) * 79982900052756600456860210938007637544018861727342644885711816771114117969 = (3516476427347200815179700268479944025148679486010076300670813612881 : Int) * 79982900052756600456860210938007637544018861727342644885711816771114117969 := rfl
  have hBridge19 : (q11EdgeS003G020082P02LogP2 * (q11EdgeS003G020082P02LogY ^ 2)) = q11EdgeS003G020082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P02LogY ^ 2) 2 q11EdgeS003G020082P02LogP2 q11EdgeS003G020082P02LogP3 q11EdgeS003G020082P02LogP2_exact hBridge19
theorem q11EdgeS003G020082P02LogP4_exact : (q11EdgeS003G020082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G020082P02LogP4 := by
  have hBridge1 : q11EdgeS003G020082P02LogP4 = N3.frac (53474116017139034060708090785160448171792887116178399897533312999338788933986587426479041) (344611311986354824652222859384302174409009401704894215536895484296391635020192721067867593896418241) := rfl
  have hBridge2 : q11EdgeS003G020082P02LogP3 = N3.frac (3516476427347200815179700268479944025148679486010076300670813612881) (79982900052756600456860210938007637544018861727342644885711816771114117969) := rfl
  have hBridge3 : q11EdgeS003G020082P02LogY = N3.frac (-123315580519) (2075707675033) := rfl
  have hInt4 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-123315580519 : Int) * (-123315580519 : Int) * (4308562352190902331551089 : Int) = (15206732398737972309361 : Int) * 2075707675033 * 2075707675033 := rfl
  have hBridge8 : (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) = N3.frac (15206732398737972309361) (4308562352190902331551089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P02LogY ^ 2) = (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) := pow_two q11EdgeS003G020082P02LogY
  have hBridge10 : (q11EdgeS003G020082P02LogY ^ 2) = N3.frac (15206732398737972309361) (4308562352190902331551089) := hBridge9.trans hBridge8
  have hInt11 : (79982900052756600456860210938007637544018861727342644885711816771114117969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (344611311986354824652222859384302174409009401704894215536895484296391635020192721067867593896418241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3516476427347200815179700268479944025148679486010076300670813612881 : Int) * (15206732398737972309361 : Int) * (344611311986354824652222859384302174409009401704894215536895484296391635020192721067867593896418241 : Int) = (53474116017139034060708090785160448171792887116178399897533312999338788933986587426479041 : Int) * 79982900052756600456860210938007637544018861727342644885711816771114117969 * 4308562352190902331551089 := rfl
  have hBridge15 : (q11EdgeS003G020082P02LogP3 * (q11EdgeS003G020082P02LogY ^ 2)) = N3.frac (53474116017139034060708090785160448171792887116178399897533312999338788933986587426479041) (344611311986354824652222859384302174409009401704894215536895484296391635020192721067867593896418241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (344611311986354824652222859384302174409009401704894215536895484296391635020192721067867593896418241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (344611311986354824652222859384302174409009401704894215536895484296391635020192721067867593896418241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53474116017139034060708090785160448171792887116178399897533312999338788933986587426479041 : Int) * 344611311986354824652222859384302174409009401704894215536895484296391635020192721067867593896418241 = (53474116017139034060708090785160448171792887116178399897533312999338788933986587426479041 : Int) * 344611311986354824652222859384302174409009401704894215536895484296391635020192721067867593896418241 := rfl
  have hBridge19 : (q11EdgeS003G020082P02LogP3 * (q11EdgeS003G020082P02LogY ^ 2)) = q11EdgeS003G020082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P02LogY ^ 2) 3 q11EdgeS003G020082P02LogP3 q11EdgeS003G020082P02LogP4 q11EdgeS003G020082P02LogP3_exact hBridge19
theorem q11EdgeS003G020082P02LogP5_exact : (q11EdgeS003G020082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G020082P02LogP5 := by
  have hBridge1 : q11EdgeS003G020082P02LogP5 = N3.frac (813166572531701289409601355385422232069824865901802611034539468348568139022089009851337309145988581687834602801) (1484779324963521838147203784587448150601113111058035974384107612628798420897294371337121744255664340153420531210603003014449) := rfl
  have hBridge2 : q11EdgeS003G020082P02LogP4 = N3.frac (53474116017139034060708090785160448171792887116178399897533312999338788933986587426479041) (344611311986354824652222859384302174409009401704894215536895484296391635020192721067867593896418241) := rfl
  have hBridge3 : q11EdgeS003G020082P02LogY = N3.frac (-123315580519) (2075707675033) := rfl
  have hInt4 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-123315580519 : Int) * (-123315580519 : Int) * (4308562352190902331551089 : Int) = (15206732398737972309361 : Int) * 2075707675033 * 2075707675033 := rfl
  have hBridge8 : (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) = N3.frac (15206732398737972309361) (4308562352190902331551089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P02LogY ^ 2) = (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) := pow_two q11EdgeS003G020082P02LogY
  have hBridge10 : (q11EdgeS003G020082P02LogY ^ 2) = N3.frac (15206732398737972309361) (4308562352190902331551089) := hBridge9.trans hBridge8
  have hInt11 : (344611311986354824652222859384302174409009401704894215536895484296391635020192721067867593896418241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1484779324963521838147203784587448150601113111058035974384107612628798420897294371337121744255664340153420531210603003014449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53474116017139034060708090785160448171792887116178399897533312999338788933986587426479041 : Int) * (15206732398737972309361 : Int) * (1484779324963521838147203784587448150601113111058035974384107612628798420897294371337121744255664340153420531210603003014449 : Int) = (813166572531701289409601355385422232069824865901802611034539468348568139022089009851337309145988581687834602801 : Int) * 344611311986354824652222859384302174409009401704894215536895484296391635020192721067867593896418241 * 4308562352190902331551089 := rfl
  have hBridge15 : (q11EdgeS003G020082P02LogP4 * (q11EdgeS003G020082P02LogY ^ 2)) = N3.frac (813166572531701289409601355385422232069824865901802611034539468348568139022089009851337309145988581687834602801) (1484779324963521838147203784587448150601113111058035974384107612628798420897294371337121744255664340153420531210603003014449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1484779324963521838147203784587448150601113111058035974384107612628798420897294371337121744255664340153420531210603003014449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1484779324963521838147203784587448150601113111058035974384107612628798420897294371337121744255664340153420531210603003014449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (813166572531701289409601355385422232069824865901802611034539468348568139022089009851337309145988581687834602801 : Int) * 1484779324963521838147203784587448150601113111058035974384107612628798420897294371337121744255664340153420531210603003014449 = (813166572531701289409601355385422232069824865901802611034539468348568139022089009851337309145988581687834602801 : Int) * 1484779324963521838147203784587448150601113111058035974384107612628798420897294371337121744255664340153420531210603003014449 := rfl
  have hBridge19 : (q11EdgeS003G020082P02LogP4 * (q11EdgeS003G020082P02LogY ^ 2)) = q11EdgeS003G020082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P02LogY ^ 2) 4 q11EdgeS003G020082P02LogP4 q11EdgeS003G020082P02LogP5 q11EdgeS003G020082P02LogP4_exact hBridge19
theorem q11EdgeS003G020082P02LogP6_exact : (q11EdgeS003G020082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G020082P02LogP6 := by
  have hBridge1 : q11EdgeS003G020082P02LogP6 = N3.frac (12365606464088533293149747932132036957805856105329587183112299047063805389370062978217869349406935550215108757196936543826460129120161) (6397264300849251800145268022631925163304452231334152444255260213940685046968178723419035147395832824348944872206819764588368205739426339108848684961) := rfl
  have hBridge2 : q11EdgeS003G020082P02LogP5 = N3.frac (813166572531701289409601355385422232069824865901802611034539468348568139022089009851337309145988581687834602801) (1484779324963521838147203784587448150601113111058035974384107612628798420897294371337121744255664340153420531210603003014449) := rfl
  have hBridge3 : q11EdgeS003G020082P02LogY = N3.frac (-123315580519) (2075707675033) := rfl
  have hInt4 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-123315580519 : Int) * (-123315580519 : Int) * (4308562352190902331551089 : Int) = (15206732398737972309361 : Int) * 2075707675033 * 2075707675033 := rfl
  have hBridge8 : (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) = N3.frac (15206732398737972309361) (4308562352190902331551089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P02LogY ^ 2) = (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) := pow_two q11EdgeS003G020082P02LogY
  have hBridge10 : (q11EdgeS003G020082P02LogY ^ 2) = N3.frac (15206732398737972309361) (4308562352190902331551089) := hBridge9.trans hBridge8
  have hInt11 : (1484779324963521838147203784587448150601113111058035974384107612628798420897294371337121744255664340153420531210603003014449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6397264300849251800145268022631925163304452231334152444255260213940685046968178723419035147395832824348944872206819764588368205739426339108848684961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (813166572531701289409601355385422232069824865901802611034539468348568139022089009851337309145988581687834602801 : Int) * (15206732398737972309361 : Int) * (6397264300849251800145268022631925163304452231334152444255260213940685046968178723419035147395832824348944872206819764588368205739426339108848684961 : Int) = (12365606464088533293149747932132036957805856105329587183112299047063805389370062978217869349406935550215108757196936543826460129120161 : Int) * 1484779324963521838147203784587448150601113111058035974384107612628798420897294371337121744255664340153420531210603003014449 * 4308562352190902331551089 := rfl
  have hBridge15 : (q11EdgeS003G020082P02LogP5 * (q11EdgeS003G020082P02LogY ^ 2)) = N3.frac (12365606464088533293149747932132036957805856105329587183112299047063805389370062978217869349406935550215108757196936543826460129120161) (6397264300849251800145268022631925163304452231334152444255260213940685046968178723419035147395832824348944872206819764588368205739426339108848684961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6397264300849251800145268022631925163304452231334152444255260213940685046968178723419035147395832824348944872206819764588368205739426339108848684961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6397264300849251800145268022631925163304452231334152444255260213940685046968178723419035147395832824348944872206819764588368205739426339108848684961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12365606464088533293149747932132036957805856105329587183112299047063805389370062978217869349406935550215108757196936543826460129120161 : Int) * 6397264300849251800145268022631925163304452231334152444255260213940685046968178723419035147395832824348944872206819764588368205739426339108848684961 = (12365606464088533293149747932132036957805856105329587183112299047063805389370062978217869349406935550215108757196936543826460129120161 : Int) * 6397264300849251800145268022631925163304452231334152444255260213940685046968178723419035147395832824348944872206819764588368205739426339108848684961 := rfl
  have hBridge19 : (q11EdgeS003G020082P02LogP5 * (q11EdgeS003G020082P02LogY ^ 2)) = q11EdgeS003G020082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P02LogY ^ 2) 5 q11EdgeS003G020082P02LogP5 q11EdgeS003G020082P02LogP6 q11EdgeS003G020082P02LogP5_exact hBridge19
def q11EdgeS003G020082P02LogPositive : QI := ⟨((348362779775 : Rat) / 274877906944), ((696725559551 : Rat) / 549755813888)⟩
theorem q11EdgeS003G020082P02LogPositive_exact : logPos q11EdgeS003G020082P02LogArgument q11EdgeS003G020082P02LogK = q11EdgeS003G020082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G020082P02LogArgument q11EdgeS003G020082P02LogK q11EdgeS003G020082P02LogDown q11EdgeS003G020082P02LogUp q11EdgeS003G020082P02LogY q11EdgeS003G020082P02LogH0 q11EdgeS003G020082P02LogP6 q11EdgeS003G020082P02LogPositive
    q11EdgeS003G020082P02LogDown_exact q11EdgeS003G020082P02LogUp_exact q11EdgeS003G020082P02LogY_exact q11EdgeS003G020082P02LogH0_exact q11EdgeS003G020082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P02LogDown = N3.frac (976196047257) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G020082P02LogUp = N3.frac (488098023629) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G020082P02LogY = N3.frac (-123315580519) (2075707675033) := rfl
  have hBridge7 : q11EdgeS003G020082P02LogH0 = N3.frac (5150825886730429061510998661288053272216988880779924059962090619367543032884318339071859641749782528401321150344613154478086572) (5144760360998603169180061113595507841832856929816094651240932877758786528409124996683126843845876938631602140644739405445065785) := rfl
  have hBridge8 : q11EdgeS003G020082P02LogP6 = N3.frac (12365606464088533293149747932132036957805856105329587183112299047063805389370062978217869349406935550215108757196936543826460129120161) (6397264300849251800145268022631925163304452231334152444255260213940685046968178723419035147395832824348944872206819764588368205739426339108848684961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (976196047257 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 976196047256 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G020082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2075707675033 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2075707675032 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-123315580519 : Int) * 1 < (0 : Int) * 2075707675033 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123315580518 rfl
  have hBridge16 : q11EdgeS003G020082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G020082P02LogY) = N3.frac (123315580519) (2075707675033) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-123315580519) (2075707675033))
  have hInt18 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5144760360998603169180061113595507841832856929816094651240932877758786528409124996683126843845876938631602140644739405445065785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10679018567530348354459330215042184489563798955176688284791183772014700780671466251087017057659956464470034499857557902898536241184087045905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-123315580519 : Int) * (5150825886730429061510998661288053272216988880779924059962090619367543032884318339071859641749782528401321150344613154478086572 : Int) * (10679018567530348354459330215042184489563798955176688284791183772014700780671466251087017057659956464470034499857557902898536241184087045905 : Int) = (-635177084374455798582177159220168141542835517967544416934960569860192833726843622954244251379261801431812522661298848048949070090518690868 : Int) * 2075707675033 * 5144760360998603169180061113595507841832856929816094651240932877758786528409124996683126843845876938631602140644739405445065785 := rfl
  have hBridge22 : (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogH0) = N3.frac (-635177084374455798582177159220168141542835517967544416934960569860192833726843622954244251379261801431812522661298848048949070090518690868) (10679018567530348354459330215042184489563798955176688284791183772014700780671466251087017057659956464470034499857557902898536241184087045905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10679018567530348354459330215042184489563798955176688284791183772014700780671466251087017057659956464470034499857557902898536241184087045905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10679018567530348354459330215042184489563798955176688284791183772014700780671466251087017057659956464470034499857557902898536241184087045905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-635177084374455798582177159220168141542835517967544416934960569860192833726843622954244251379261801431812522661298848048949070090518690868 : Int) * (10679018567530348354459330215042184489563798955176688284791183772014700780671466251087017057659956464470034499857557902898536241184087045905 : Int) = (-1270354168748911597164354318440336283085671035935088833869921139720385667453687245908488502758523602863625045322597696097898140181037381736 : Int) * 1 * 10679018567530348354459330215042184489563798955176688284791183772014700780671466251087017057659956464470034499857557902898536241184087045905 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogH0)) = N3.frac (-1270354168748911597164354318440336283085671035935088833869921139720385667453687245908488502758523602863625045322597696097898140181037381736) (10679018567530348354459330215042184489563798955176688284791183772014700780671466251087017057659956464470034499857557902898536241184087045905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6397264300849251800145268022631925163304452231334152444255260213940685046968178723419035147395832824348944872206819764588368205739426339108848684961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13278850608487410701497124258913954606243533388640222641794680315859245533809626663522543394417114616382094232595105153480594152610722452974790944977796782278713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (123315580519 : Int) * (12365606464088533293149747932132036957805856105329587183112299047063805389370062978217869349406935550215108757196936543826460129120161 : Int) * (13278850608487410701497124258913954606243533388640222641794680315859245533809626663522543394417114616382094232595105153480594152610722452974790944977796782278713 : Int) = (1524871939588576409256019972249381950809791854126498453312115110157403664023410147878526610881413105739594811718460849110365416415260350421743559 : Int) * 2075707675033 * 6397264300849251800145268022631925163304452231334152444255260213940685046968178723419035147395832824348944872206819764588368205739426339108848684961 := rfl
  have hBridge32 : ((-q11EdgeS003G020082P02LogY) * q11EdgeS003G020082P02LogP6) = N3.frac (1524871939588576409256019972249381950809791854126498453312115110157403664023410147878526610881413105739594811718460849110365416415260350421743559) (13278850608487410701497124258913954606243533388640222641794680315859245533809626663522543394417114616382094232595105153480594152610722452974790944977796782278713) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2075707675033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-123315580519 : Int) * (-123315580519 : Int) * (4308562352190902331551089 : Int) = (15206732398737972309361 : Int) * 2075707675033 * 2075707675033 := rfl
  have hBridge37 : (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) = N3.frac (15206732398737972309361) (4308562352190902331551089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G020082P02LogY ^ 2) = (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogY) := pow_two q11EdgeS003G020082P02LogY
  have hBridge39 : (q11EdgeS003G020082P02LogY ^ 2) = N3.frac (15206732398737972309361) (4308562352190902331551089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4308562352190902331551089 - (15206732398737972309361 : Int) * 1) * (4308562352190902331551089 : Int) = (4293355619792164359241728 : Int) * 1 * 4308562352190902331551089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G020082P02LogY ^ 2)) = N3.frac (4293355619792164359241728) (4308562352190902331551089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13278850608487410701497124258913954606243533388640222641794680315859245533809626663522543394417114616382094232595105153480594152610722452974790944977796782278713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4308562352190902331551089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (13231983948274542557438257865303548992409336886450484833057832637789985164390983282947270067863161094566760285439000875197185398268228078559613787712405452619776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4293355619792164359241728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1524871939588576409256019972249381950809791854126498453312115110157403664023410147878526610881413105739594811718460849110365416415260350421743559 : Int) * 4308562352190902331551089 * (13231983948274542557438257865303548992409336886450484833057832637789985164390983282947270067863161094566760285439000875197185398268228078559613787712405452619776 : Int) = (1524871939588576409256019972249381950809791854126498453312115110157403664023410147878526610881413105739594811718460849110365416415260350421743559 : Int) * 13278850608487410701497124258913954606243533388640222641794680315859245533809626663522543394417114616382094232595105153480594152610722452974790944977796782278713 * (4293355619792164359241728 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G020082P02LogY) * q11EdgeS003G020082P02LogP6) / ((1 : Rat) - (q11EdgeS003G020082P02LogY ^ 2))) = N3.frac (1524871939588576409256019972249381950809791854126498453312115110157403664023410147878526610881413105739594811718460849110365416415260350421743559) (13231983948274542557438257865303548992409336886450484833057832637789985164390983282947270067863161094566760285439000875197185398268228078559613787712405452619776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (13231983948274542557438257865303548992409336886450484833057832637789985164390983282947270067863161094566760285439000875197185398268228078559613787712405452619776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6615991974137271278719128932651774496204668443225242416528916318894992582195491641473635033931580547283380142719500437598592699134114039279806893856202726309888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1524871939588576409256019972249381950809791854126498453312115110157403664023410147878526610881413105739594811718460849110365416415260350421743559 : Int) * (6615991974137271278719128932651774496204668443225242416528916318894992582195491641473635033931580547283380142719500437598592699134114039279806893856202726309888 : Int) = (1524871939588576409256019972249381950809791854126498453312115110157403664023410147878526610881413105739594811718460849110365416415260350421743559 : Int) * 1 * 13231983948274542557438257865303548992409336886450484833057832637789985164390983282947270067863161094566760285439000875197185398268228078559613787712405452619776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G020082P02LogY) * q11EdgeS003G020082P02LogP6) / ((1 : Rat) - (q11EdgeS003G020082P02LogY ^ 2)))) = N3.frac (1524871939588576409256019972249381950809791854126498453312115110157403664023410147878526610881413105739594811718460849110365416415260350421743559) (6615991974137271278719128932651774496204668443225242416528916318894992582195491641473635033931580547283380142719500437598592699134114039279806893856202726309888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G020082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G020082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G020082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G020082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((488098023629 : Int) * 1099511627776 - (976196047257 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G020082P02LogUp - q11EdgeS003G020082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (976196047257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (976196047257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (976196047257 : Int) = (1 : Int) * 1099511627776 * (976196047257 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G020082P02LogUp - q11EdgeS003G020082P02LogDown) / q11EdgeS003G020082P02LogDown) = N3.frac (1) (976196047257) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (10679018567530348354459330215042184489563798955176688284791183772014700780671466251087017057659956464470034499857557902898536241184087045905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6615991974137271278719128932651774496204668443225242416528916318894992582195491641473635033931580547283380142719500437598592699134114039279806893856202726309888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (849052303347616480768954879690311060346265783547239443454544260924857381381754760655783162687886170234700451649002556158486063055544635040908551378212683209768960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1270354168748911597164354318440336283085671035935088833869921139720385667453687245908488502758523602863625045322597696097898140181037381736 : Int) * 6615991974137271278719128932651774496204668443225242416528916318894992582195491641473635033931580547283380142719500437598592699134114039279806893856202726309888 - (1524871939588576409256019972249381950809791854126498453312115110157403664023410147878526610881413105739594811718460849110365416415260350421743559 : Int) * 10679018567530348354459330215042184489563798955176688284791183772014700780671466251087017057659956464470034499857557902898536241184087045905) * (849052303347616480768954879690311060346265783547239443454544260924857381381754760655783162687886170234700451649002556158486063055544635040908551378212683209768960 : Int) = (-101001522398602845727396777559925057413506740756617267098541689570459704996813407389829671505765688642844910697803217657921305004992593190811031026404573594798957 : Int) * 10679018567530348354459330215042184489563798955176688284791183772014700780671466251087017057659956464470034499857557902898536241184087045905 * 6615991974137271278719128932651774496204668443225242416528916318894992582195491641473635033931580547283380142719500437598592699134114039279806893856202726309888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082P02LogY) * q11EdgeS003G020082P02LogP6) / ((1 : Rat) - (q11EdgeS003G020082P02LogY ^ 2))))) = N3.frac (-101001522398602845727396777559925057413506740756617267098541689570459704996813407389829671505765688642844910697803217657921305004992593190811031026404573594798957) (849052303347616480768954879690311060346265783547239443454544260924857381381754760655783162687886170234700451649002556158486063055544635040908551378212683209768960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G020082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (849052303347616480768954879690311060346265783547239443454544260924857381381754760655783162687886170234700451649002556158486063055544635040908551378212683209768960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (80971937498819015576262939423590761217714861254428810449079919903264749658751941743448559063709847472639126934910064330910307221941436294642310273953693696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-101001522398602845727396777559925057413506740756617267098541689570459704996813407389829671505765688642844910697803217657921305004992593190811031026404573594798957 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 849052303347616480768954879690311060346265783547239443454544260924857381381754760655783162687886170234700451649002556158486063055544635040908551378212683209768960) * (80971937498819015576262939423590761217714861254428810449079919903264749658751941743448559063709847472639126934910064330910307221941436294642310273953693696000000000000000000000 : Int) = (102618684580617209474949755260131249674029124610999667510012608692428759549490349027561046335129157180688356751647060908126064178723153689431866576753011181632951215335975842339 : Int) * 849052303347616480768954879690311060346265783547239443454544260924857381381754760655783162687886170234700451649002556158486063055544635040908551378212683209768960 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082P02LogY) * q11EdgeS003G020082P02LogP6) / ((1 : Rat) - (q11EdgeS003G020082P02LogY ^ 2))))) + ((q11EdgeS003G020082P02LogK : Rat) * L2.lo)) = N3.frac (102618684580617209474949755260131249674029124610999667510012608692428759549490349027561046335129157180688356751647060908126064178723153689431866576753011181632951215335975842339) (80971937498819015576262939423590761217714861254428810449079919903264749658751941743448559063709847472639126934910064330910307221941436294642310273953693696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (10679018567530348354459330215042184489563798955176688284791183772014700780671466251087017057659956464470034499857557902898536241184087045905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6615991974137271278719128932651774496204668443225242416528916318894992582195491641473635033931580547283380142719500437598592699134114039279806893856202726309888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2547156910042849442306864639070933181038797350641718330363632782774572144145264281967349488063658510704101354947007668475458189166633905122725654134638049629306880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1270354168748911597164354318440336283085671035935088833869921139720385667453687245908488502758523602863625045322597696097898140181037381736 : Int) * 6615991974137271278719128932651774496204668443225242416528916318894992582195491641473635033931580547283380142719500437598592699134114039279806893856202726309888 + (1524871939588576409256019972249381950809791854126498453312115110157403664023410147878526610881413105739594811718460849110365416415260350421743559 : Int) * 10679018567530348354459330215042184489563798955176688284791183772014700780671466251087017057659956464470034499857557902898536241184087045905) * (2547156910042849442306864639070933181038797350641718330363632782774572144145264281967349488063658510704101354947007668475458189166633905122725654134638049629306880 : Int) = (-303004567195807363030796849475940045105141590245749677755897391307570064661805400968667716491483199463044353405318233485758891800123964591062453328743896041856441 : Int) * 10679018567530348354459330215042184489563798955176688284791183772014700780671466251087017057659956464470034499857557902898536241184087045905 * 6615991974137271278719128932651774496204668443225242416528916318894992582195491641473635033931580547283380142719500437598592699134114039279806893856202726309888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P02LogY) * q11EdgeS003G020082P02LogP6) / ((1 : Rat) - (q11EdgeS003G020082P02LogY ^ 2))))) = N3.frac (-303004567195807363030796849475940045105141590245749677755897391307570064661805400968667716491483199463044353405318233485758891800123964591062453328743896041856441) (2547156910042849442306864639070933181038797350641718330363632782774572144145264281967349488063658510704101354947007668475458189166633905122725654134638049629306880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2547156910042849442306864639070933181038797350641718330363632782774572144145264281967349488063658510704101354947007668475458189166633905122725654134638049629306880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (976196047257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2547156910042849442306864639070933181038797350641718330363632782774572144145264281967349488063658510704101354947007668475458189166633905122725654134638049629306880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-303004567195807363030796849475940045105141590245749677755897391307570064661805400968667716491483199463044353405318233485758891800123964591062453328743896041856441 : Int) * 976196047257 + (1 : Int) * 2547156910042849442306864639070933181038797350641718330363632782774572144145264281967349488063658510704101354947007668475458189166633905122725654134638049629306880) * (2547156910042849442306864639070933181038797350641718330363632782774572144145264281967349488063658510704101354947007668475458189166633905122725654134638049629306880 : Int) = (-303004567193198095233411200342719622617778983048276968361806562730303463787711658895254902754592236250935914120486513143067055904579044028593110200408011200732601 : Int) * 2547156910042849442306864639070933181038797350641718330363632782774572144145264281967349488063658510704101354947007668475458189166633905122725654134638049629306880 * 976196047257 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P02LogY) * q11EdgeS003G020082P02LogP6) / ((1 : Rat) - (q11EdgeS003G020082P02LogY ^ 2))))) + ((q11EdgeS003G020082P02LogUp - q11EdgeS003G020082P02LogDown) / q11EdgeS003G020082P02LogDown)) = N3.frac (-303004567193198095233411200342719622617778983048276968361806562730303463787711658895254902754592236250935914120486513143067055904579044028593110200408011200732601) (2547156910042849442306864639070933181038797350641718330363632782774572144145264281967349488063658510704101354947007668475458189166633905122725654134638049629306880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G020082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2547156910042849442306864639070933181038797350641718330363632782774572144145264281967349488063658510704101354947007668475458189166633905122725654134638049629306880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (242915812496457046728788818270772283653144583763286431347239759709794248976255825230345677191129542417917380804730192992730921665824308883926930821861081088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-303004567193198095233411200342719622617778983048276968361806562730303463787711658895254902754592236250935914120486513143067055904579044028593110200408011200732601 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2547156910042849442306864639070933181038797350641718330363632782774572144145264281967349488063658510704101354947007668475458189166633905122725654134638049629306880) * (242915812496457046728788818270772283653144583763286431347239759709794248976255825230345677191129542417917380804730192992730921665824308883926930821861081088000000000000000000000 : Int) = (307856053742100579569437111216217308640785014108927185064817956528713651377148398923635369082272252258153700640249491979225248144946769616344658573598856065527756206076942657943 : Int) * 2547156910042849442306864639070933181038797350641718330363632782774572144145264281967349488063658510704101354947007668475458189166633905122725654134638049629306880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P02LogY) * q11EdgeS003G020082P02LogP6) / ((1 : Rat) - (q11EdgeS003G020082P02LogY ^ 2))))) + ((q11EdgeS003G020082P02LogUp - q11EdgeS003G020082P02LogDown) / q11EdgeS003G020082P02LogDown)) + ((q11EdgeS003G020082P02LogK : Rat) * L2.hi)) = N3.frac (307856053742100579569437111216217308640785014108927185064817956528713651377148398923635369082272252258153700640249491979225248144946769616344658573598856065527756206076942657943) (242915812496457046728788818270772283653144583763286431347239759709794248976255825230345677191129542417917380804730192992730921665824308883926930821861081088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (80971937498819015576262939423590761217714861254428810449079919903264749658751941743448559063709847472639126934910064330910307221941436294642310273953693696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1393451119100 : Int) * 80971937498819015576262939423590761217714861254428810449079919903264749658751941743448559063709847472639126934910064330910307221941436294642310273953693696000000000000000000000 ≤ (102618684580617209474949755260131249674029124610999667510012608692428759549490349027561046335129157180688356751647060908126064178723153689431866576753011181632951215335975842339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41727705456851366221673485251180033787531466976556207153843183607401758789625022538683664498316026276677708379945290821032818896767003001550102756960190932856293143566629208064 rfl
  have hInt115 : (102618684580617209474949755260131249674029124610999667510012608692428759549490349027561046335129157180688356751647060908126064178723153689431866576753011181632951215335975842339 : Int) * 1099511627776 < ((1393451119100 : Int)+1) * 80971937498819015576262939423590761217714861254428810449079919903264749658751941743448559063709847472639126934910064330910307221941436294642310273953693696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39244232041967649354589454172410727430183394277872603295236736295862990869126919204764894565393821195961418554964773509877488325174433293092207516993502763143706856433370791935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082P02LogY) * q11EdgeS003G020082P02LogP6) / ((1 : Rat) - (q11EdgeS003G020082P02LogY ^ 2))))) + ((q11EdgeS003G020082P02LogK : Rat) * L2.lo))) = N3.frac (1393451119100) 1099511627776 := root129_rdn_cert (1393451119100 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (242915812496457046728788818270772283653144583763286431347239759709794248976255825230345677191129542417917380804730192992730921665824308883926930821861081088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1393451119102 : Int)-1) * 242915812496457046728788818270772283653144583763286431347239759709794248976255825230345677191129542417917380804730192992730921665824308883926930821861081088000000000000000000000 < (307856053742100579569437111216217308640785014108927185064817956528713651377148398923635369082272252258153700640249491979225248144946769616344658573598856065527756206076942657943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155991982096577319703285816967592162665343585255737157024826082663516945543075992078556192651243443248868928750397409797896689782096498066099413428647484764545324936319905824767 rfl
  have hInt119 : (307856053742100579569437111216217308640785014108927185064817956528713651377148398923635369082272252258153700640249491979225248144946769616344658573598856065527756206076942657943 : Int) * 1099511627776 ≤ (1393451119102 : Int) * 242915812496457046728788818270772283653144583763286431347239759709794248976255825230345677191129542417917380804730192992730921665824308883926930821861081088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86923830399879727025503001303180120987800998507549274322413677046277303433179833151789484539886099169048452054332783194834231883727810817827517393213596323454675063680094175232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P02LogY) * q11EdgeS003G020082P02LogP6) / ((1 : Rat) - (q11EdgeS003G020082P02LogY ^ 2))))) + ((q11EdgeS003G020082P02LogUp - q11EdgeS003G020082P02LogDown) / q11EdgeS003G020082P02LogDown)) + ((q11EdgeS003G020082P02LogK : Rat) * L2.hi))) = N3.frac (1393451119102) 1099511627776 := root129_rup_cert (1393451119102 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G020082P02LogPositive.lo = N3.frac (348362779775) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G020082P02LogPositive.hi = N3.frac (696725559551) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1393451119100 : Int) * 274877906944 = (348362779775 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082P02LogY) * q11EdgeS003G020082P02LogP6) / ((1 : Rat) - (q11EdgeS003G020082P02LogY ^ 2))))) + ((q11EdgeS003G020082P02LogK : Rat) * L2.lo))) = q11EdgeS003G020082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1393451119102 : Int) * 549755813888 = (696725559551 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G020082P02LogY * q11EdgeS003G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P02LogY) * q11EdgeS003G020082P02LogP6) / ((1 : Rat) - (q11EdgeS003G020082P02LogY ^ 2))))) + ((q11EdgeS003G020082P02LogUp - q11EdgeS003G020082P02LogDown) / q11EdgeS003G020082P02LogDown)) + ((q11EdgeS003G020082P02LogK : Rat) * L2.hi))) = q11EdgeS003G020082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G020082P02LogValue : QI := ⟨((348362779775 : Rat) / 274877906944), ((696725559551 : Rat) / 549755813888)⟩
theorem q11EdgeS003G020082P02LogValue_exact : logI q11EdgeS003G020082P02LogArgument = q11EdgeS003G020082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G020082P02LogArgument q11EdgeS003G020082P02LogK q11EdgeS003G020082P02LogPositive q11EdgeS003G020082P02LogValue q11EdgeS003G020082P02LogK_exact q11EdgeS003G020082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P02LogArgument = N3.frac (5760461872073438179691342796134817400744361) (1622034535864611819557033574258384025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1622034535864611819557033574258384025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1622034535864611819557033574258384024999999 rfl
  have hInt7 : (0 : Int) * 1622034535864611819557033574258384025000000 < (5760461872073438179691342796134817400744361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5760461872073438179691342796134817400744360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G020082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082P02LogPositive.lo = N3.frac (348362779775) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G020082P02LogPositive.hi = N3.frac (696725559551) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G020082P02LogValue.lo = N3.frac (348362779775) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G020082P02LogValue.hi = N3.frac (696725559551) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (348362779775 : Int) * 274877906944 = (348362779775 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G020082P02LogPositive.lo = q11EdgeS003G020082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (696725559551 : Int) * 549755813888 = (696725559551 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G020082P02LogPositive.hi = q11EdgeS003G020082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G020082P02AtanMagnitude : Rat := ((2367661004019794544269 : Rat) / 393247049725000000000)
def q11EdgeS003G020082P02AtanReduced : Rat := ((393247049725000000000 : Rat) / 2367661004019794544269)
def q11EdgeS003G020082P02AtanRatio : Rat := ((-794672805119794544269 : Rat) / 9863891065804178177076)
def q11EdgeS003G020082P02AtanDown : Rat := ((-88580863645 : Rat) / 1099511627776)
def q11EdgeS003G020082P02AtanUp : Rat := ((-22145215911 : Rat) / 274877906944)
def q11EdgeS003G020082P02AtanIndex : Nat := 1
theorem q11EdgeS003G020082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G020082P02AtanArgument = q11EdgeS003G020082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G020082P02AtanArgument = N3.frac (2367661004019794544269) (393247049725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (0 : Int) * 393247049725000000000 ≤ (2367661004019794544269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2367661004019794544269 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G020082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G020082P02AtanMagnitude = N3.frac (2367661004019794544269) (393247049725000000000) := rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2367661004019794544269 : Int) * 393247049725000000000 = (2367661004019794544269 : Int) * 393247049725000000000 := rfl
  have hBridge11 : q11EdgeS003G020082P02AtanArgument = q11EdgeS003G020082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G020082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G020082P02AtanMagnitude = q11EdgeS003G020082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G020082P02AtanMagnitude = N3.frac (2367661004019794544269) (393247049725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (1 : Int) * 393247049725000000000 < (2367661004019794544269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1974413954294794544268 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G020082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2367661004019794544269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2367661004019794544269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 393247049725000000000 * (2367661004019794544269 : Int) = (393247049725000000000 : Int) * 1 * (2367661004019794544269 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G020082P02AtanMagnitude) = N3.frac (393247049725000000000) (2367661004019794544269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G020082P02AtanReduced = N3.frac (393247049725000000000) (2367661004019794544269) := rfl
  have hInt14 : (2367661004019794544269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2367661004019794544269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (393247049725000000000 : Int) * 2367661004019794544269 = (393247049725000000000 : Int) * 2367661004019794544269 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G020082P02AtanMagnitude) = q11EdgeS003G020082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G020082P02AtanIndex_exact : atIdx q11EdgeS003G020082P02AtanReduced = q11EdgeS003G020082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G020082P02AtanReduced = N3.frac (393247049725000000000) (2367661004019794544269) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2367661004019794544269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2367661004019794544268 rfl
  have hInt12 : (1 : Int) * 2367661004019794544269 ≤ (393247049725000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 778315393780205455731 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G020082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2367661004019794544269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2367661004019794544268 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (393247049725000000000 : Int) * 8 < (3 : Int) * 2367661004019794544269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3957006614259383632806 rfl
  have hBridge25 : q11EdgeS003G020082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G020082P02AtanIndex]
theorem q11EdgeS003G020082P02AtanRatio_exact : (q11EdgeS003G020082P02AtanReduced - (q11EdgeS003G020082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G020082P02AtanReduced * ((q11EdgeS003G020082P02AtanIndex : Rat) / 4)) = q11EdgeS003G020082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G020082P02AtanReduced = N3.frac (393247049725000000000) (2367661004019794544269) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G020082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G020082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G020082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G020082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2367661004019794544269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9470644016079178177076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((393247049725000000000 : Int) * 4 - (1 : Int) * 2367661004019794544269) * (9470644016079178177076 : Int) = (-794672805119794544269 : Int) * 2367661004019794544269 * 4 := rfl
  have hBridge16 : (q11EdgeS003G020082P02AtanReduced - ((q11EdgeS003G020082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-794672805119794544269) (9470644016079178177076) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2367661004019794544269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2367661004019794544269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (393247049725000000000 : Int) * (1 : Int) * (2367661004019794544269 : Int) = (98311762431250000000 : Int) * 2367661004019794544269 * 4 := rfl
  have hBridge22 : (q11EdgeS003G020082P02AtanReduced * ((q11EdgeS003G020082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (98311762431250000000) (2367661004019794544269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2367661004019794544269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2367661004019794544269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2367661004019794544269 + (98311762431250000000 : Int) * 1) * (2367661004019794544269 : Int) = (2465972766451044544269 : Int) * 1 * 2367661004019794544269 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G020082P02AtanReduced * ((q11EdgeS003G020082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2465972766451044544269) (2367661004019794544269) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9470644016079178177076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2367661004019794544269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9863891065804178177076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2465972766451044544269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-794672805119794544269 : Int) * 2367661004019794544269 * (9863891065804178177076 : Int) = (-794672805119794544269 : Int) * 9470644016079178177076 * (2465972766451044544269 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082P02AtanReduced - ((q11EdgeS003G020082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082P02AtanReduced * ((q11EdgeS003G020082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-794672805119794544269) (9863891065804178177076) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G020082P02AtanRatio = N3.frac (-794672805119794544269) (9863891065804178177076) := rfl
  have hInt35 : (9863891065804178177076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9863891065804178177076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-794672805119794544269 : Int) * 9863891065804178177076 = (-794672805119794544269 : Int) * 9863891065804178177076 := rfl
  have hBridge38 : ((q11EdgeS003G020082P02AtanReduced - ((q11EdgeS003G020082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082P02AtanReduced * ((q11EdgeS003G020082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G020082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G020082P02AtanDown_exact : rdn q11EdgeS003G020082P02AtanRatio = q11EdgeS003G020082P02AtanDown := by
  have hBridge1 : q11EdgeS003G020082P02AtanRatio = N3.frac (-794672805119794544269) (9863891065804178177076) := rfl
  have hInt2 : 0 < (9863891065804178177076 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-88580863645 : Int) * 9863891065804178177076 ≤ (-794672805119794544269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2548303326961538786276 rfl
  have hInt4 : (-794672805119794544269 : Int) * 1099511627776 < ((-88580863645 : Int)+1) * 9863891065804178177076 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7315587738842639390799 rfl
  have hBridge5 : (rdn q11EdgeS003G020082P02AtanRatio) = N3.frac (-88580863645) 1099511627776 := root129_rdn_cert (-88580863645 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082P02AtanDown = N3.frac (-88580863645) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-88580863645 : Int) * 1099511627776 = (-88580863645 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G020082P02AtanRatio) = q11EdgeS003G020082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G020082P02AtanUp_exact : rup q11EdgeS003G020082P02AtanRatio = q11EdgeS003G020082P02AtanUp := by
  have hBridge1 : q11EdgeS003G020082P02AtanRatio = N3.frac (-794672805119794544269) (9863891065804178177076) := rfl
  have hInt2 : 0 < (9863891065804178177076 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-88580863644 : Int)-1) * 9863891065804178177076 < (-794672805119794544269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2548303326961538786275 rfl
  have hInt4 : (-794672805119794544269 : Int) * 1099511627776 ≤ (-88580863644 : Int) * 9863891065804178177076 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7315587738842639390800 rfl
  have hBridge5 : (rup q11EdgeS003G020082P02AtanRatio) = N3.frac (-88580863644) 1099511627776 := root129_rup_cert (-88580863644 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082P02AtanUp = N3.frac (-22145215911) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-88580863644 : Int) * 274877906944 = (-22145215911 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G020082P02AtanRatio) = q11EdgeS003G020082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G020082P02AtanH0 : Rat := ((1785642573814182593761960351844518873193125977022624242592264143212816863811848925219806116166913878884082814364701654458793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G020082P02AtanH1 : Rat := ((491500361678164185824958987436617892602869809172721978654971698627891954563377207651511377930904991 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G020082P02AtanH2 : Rat := ((1218776971862434855011562161769818986636993406791919850408216002751243784893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G020082P02AtanH3 : Rat := ((143962125054001846247054976936322905723523128633199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G020082P02AtanH4 : Rat := ((13227564891124074177593711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G020082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082P02AtanP1 : Rat := ((7846569404094082686025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G020082P02AtanP2 : Rat := ((61568651413265367867228658310009678730300625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G020082P02AtanP3 : Rat := ((483102696430661939339698042692350889815709099565771494355736265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G020082P02AtanP4 : Rat := ((3790698836848183579996295479810300683629049713652833022594260817086707732236502875390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G020082P02AtanP5 : Rat := ((29743981513347984200256638901571357006494104414521995414787683278465088878278096632771049344506885871103515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G020082P02AtanP6 : Rat := ((233388215298576304104662874497025383492116007865744791218346364113912537722362566842915497131717594504709756821822478180820556640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G020082P02AtanH6_exact : hsum (-q11EdgeS003G020082P02AtanDown ^ 2) 6 0 = q11EdgeS003G020082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G020082P02AtanDown = N3.frac (-88580863645) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-88580863645 : Int) * (-88580863645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7846569404094082686025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P02AtanDown ^ 2) = (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) := pow_two q11EdgeS003G020082P02AtanDown
  have hBridge8 : (q11EdgeS003G020082P02AtanDown ^ 2) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P02AtanDown ^ 2)) = N3.frac (-7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G020082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G020082P02AtanH5_exact : hsum (-q11EdgeS003G020082P02AtanDown ^ 2) 5 1 = q11EdgeS003G020082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G020082P02AtanDown = N3.frac (-88580863645) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-88580863645 : Int) * (-88580863645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7846569404094082686025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P02AtanDown ^ 2) = (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) := pow_two q11EdgeS003G020082P02AtanDown
  have hBridge8 : (q11EdgeS003G020082P02AtanDown ^ 2) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P02AtanDown ^ 2)) = N3.frac (-7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7846569404094082686025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P02AtanDown ^ 2)) * q11EdgeS003G020082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082P02AtanDown ^ 2)) * q11EdgeS003G020082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082P02AtanDown ^ 2)) * q11EdgeS003G020082P02AtanH6)) = q11EdgeS003G020082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P02AtanDown ^ 2) 5 0 q11EdgeS003G020082P02AtanH6 q11EdgeS003G020082P02AtanH5 q11EdgeS003G020082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_84dd1444ad0faf26 : q11EdgeS003G020082P02AtanH4 = N3.frac (13227564891124074177593711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G020082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P02AtanH4_exact : hsum (-q11EdgeS003G020082P02AtanDown ^ 2) 4 2 = q11EdgeS003G020082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G020082P02AtanDown = N3.frac (-88580863645) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-88580863645 : Int) * (-88580863645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7846569404094082686025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P02AtanDown ^ 2) = (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) := pow_two q11EdgeS003G020082P02AtanDown
  have hBridge8 : (q11EdgeS003G020082P02AtanDown ^ 2) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P02AtanDown ^ 2)) = N3.frac (-7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P02AtanH4 = N3.frac (13227564891124074177593711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_84dd1444ad0faf26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7846569404094082686025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7846569404094082686025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P02AtanDown ^ 2)) * q11EdgeS003G020082P02AtanH5) = N3.frac (-7846569404094082686025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7846569404094082686025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13227564891124074177593711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082P02AtanDown ^ 2)) * q11EdgeS003G020082P02AtanH5)) = N3.frac (13227564891124074177593711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13227564891124074177593711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13227564891124074177593711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082P02AtanDown ^ 2)) * q11EdgeS003G020082P02AtanH5)) = q11EdgeS003G020082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P02AtanDown ^ 2) 4 1 q11EdgeS003G020082P02AtanH5 q11EdgeS003G020082P02AtanH4 q11EdgeS003G020082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4b2e05a4ba65f5b1 : q11EdgeS003G020082P02AtanH3 = N3.frac (143962125054001846247054976936322905723523128633199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G020082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P02AtanH3_exact : hsum (-q11EdgeS003G020082P02AtanDown ^ 2) 3 3 = q11EdgeS003G020082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G020082P02AtanDown = N3.frac (-88580863645) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-88580863645 : Int) * (-88580863645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7846569404094082686025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P02AtanDown ^ 2) = (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) := pow_two q11EdgeS003G020082P02AtanDown
  have hBridge8 : (q11EdgeS003G020082P02AtanDown ^ 2) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P02AtanDown ^ 2)) = N3.frac (-7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P02AtanH3 = N3.frac (143962125054001846247054976936322905723523128633199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4b2e05a4ba65f5b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P02AtanH4 = N3.frac (13227564891124074177593711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_84dd1444ad0faf26
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7846569404094082686025 : Int) * (13227564891124074177593711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-103791005965363236444260214655587603202027588775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P02AtanDown ^ 2)) * q11EdgeS003G020082P02AtanH4) = N3.frac (-103791005965363236444260214655587603202027588775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-103791005965363236444260214655587603202027588775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143962125054001846247054976936322905723523128633199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082P02AtanDown ^ 2)) * q11EdgeS003G020082P02AtanH4)) = N3.frac (143962125054001846247054976936322905723523128633199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143962125054001846247054976936322905723523128633199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143962125054001846247054976936322905723523128633199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082P02AtanDown ^ 2)) * q11EdgeS003G020082P02AtanH4)) = q11EdgeS003G020082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P02AtanDown ^ 2) 3 2 q11EdgeS003G020082P02AtanH4 q11EdgeS003G020082P02AtanH3 q11EdgeS003G020082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_40a251aaeb613356 : q11EdgeS003G020082P02AtanH2 = N3.frac (1218776971862434855011562161769818986636993406791919850408216002751243784893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G020082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P02AtanH2_exact : hsum (-q11EdgeS003G020082P02AtanDown ^ 2) 2 4 = q11EdgeS003G020082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G020082P02AtanDown = N3.frac (-88580863645) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-88580863645 : Int) * (-88580863645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7846569404094082686025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P02AtanDown ^ 2) = (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) := pow_two q11EdgeS003G020082P02AtanDown
  have hBridge8 : (q11EdgeS003G020082P02AtanDown ^ 2) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P02AtanDown ^ 2)) = N3.frac (-7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P02AtanH2 = N3.frac (1218776971862434855011562161769818986636993406791919850408216002751243784893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40a251aaeb613356
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P02AtanH3 = N3.frac (143962125054001846247054976936322905723523128633199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4b2e05a4ba65f5b1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7846569404094082686025 : Int) * (143962125054001846247054976936322905723523128633199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1129608805797097077932601249004708966290586748576817514011418948908343975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P02AtanDown ^ 2)) * q11EdgeS003G020082P02AtanH3) = N3.frac (-1129608805797097077932601249004708966290586748576817514011418948908343975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1129608805797097077932601249004708966290586748576817514011418948908343975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218776971862434855011562161769818986636993406791919850408216002751243784893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082P02AtanDown ^ 2)) * q11EdgeS003G020082P02AtanH3)) = N3.frac (1218776971862434855011562161769818986636993406791919850408216002751243784893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218776971862434855011562161769818986636993406791919850408216002751243784893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218776971862434855011562161769818986636993406791919850408216002751243784893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082P02AtanDown ^ 2)) * q11EdgeS003G020082P02AtanH3)) = q11EdgeS003G020082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P02AtanDown ^ 2) 2 3 q11EdgeS003G020082P02AtanH3 q11EdgeS003G020082P02AtanH2 q11EdgeS003G020082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3590bbb028ed0b7e : q11EdgeS003G020082P02AtanH1 = N3.frac (491500361678164185824958987436617892602869809172721978654971698627891954563377207651511377930904991) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G020082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P02AtanH1_exact : hsum (-q11EdgeS003G020082P02AtanDown ^ 2) 1 5 = q11EdgeS003G020082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G020082P02AtanDown = N3.frac (-88580863645) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-88580863645 : Int) * (-88580863645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7846569404094082686025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P02AtanDown ^ 2) = (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) := pow_two q11EdgeS003G020082P02AtanDown
  have hBridge8 : (q11EdgeS003G020082P02AtanDown ^ 2) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P02AtanDown ^ 2)) = N3.frac (-7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P02AtanH1 = N3.frac (491500361678164185824958987436617892602869809172721978654971698627891954563377207651511377930904991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3590bbb028ed0b7e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P02AtanH2 = N3.frac (1218776971862434855011562161769818986636993406791919850408216002751243784893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40a251aaeb613356
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7846569404094082686025 : Int) * (1218776971862434855011562161769818986636993406791919850408216002751243784893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1912643619566043208291026688548645870354935491664811202794912779040802091950759403792864151444065 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P02AtanDown ^ 2)) * q11EdgeS003G020082P02AtanH2) = N3.frac (-1912643619566043208291026688548645870354935491664811202794912779040802091950759403792864151444065) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1912643619566043208291026688548645870354935491664811202794912779040802091950759403792864151444065 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491500361678164185824958987436617892602869809172721978654971698627891954563377207651511377930904991 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082P02AtanDown ^ 2)) * q11EdgeS003G020082P02AtanH2)) = N3.frac (491500361678164185824958987436617892602869809172721978654971698627891954563377207651511377930904991) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491500361678164185824958987436617892602869809172721978654971698627891954563377207651511377930904991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491500361678164185824958987436617892602869809172721978654971698627891954563377207651511377930904991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082P02AtanDown ^ 2)) * q11EdgeS003G020082P02AtanH2)) = q11EdgeS003G020082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P02AtanDown ^ 2) 1 4 q11EdgeS003G020082P02AtanH2 q11EdgeS003G020082P02AtanH1 q11EdgeS003G020082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_394cf47e58358ec1 : q11EdgeS003G020082P02AtanH0 = N3.frac (1785642573814182593761960351844518873193125977022624242592264143212816863811848925219806116166913878884082814364701654458793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G020082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P02AtanH0_exact : hsum (-q11EdgeS003G020082P02AtanDown ^ 2) 0 6 = q11EdgeS003G020082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G020082P02AtanDown = N3.frac (-88580863645) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-88580863645 : Int) * (-88580863645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7846569404094082686025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P02AtanDown ^ 2) = (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) := pow_two q11EdgeS003G020082P02AtanDown
  have hBridge8 : (q11EdgeS003G020082P02AtanDown ^ 2) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P02AtanDown ^ 2)) = N3.frac (-7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P02AtanH0 = N3.frac (1785642573814182593761960351844518873193125977022624242592264143212816863811848925219806116166913878884082814364701654458793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_394cf47e58358ec1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P02AtanH1 = N3.frac (491500361678164185824958987436617892602869809172721978654971698627891954563377207651511377930904991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3590bbb028ed0b7e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7846569404094082686025 : Int) * (491500361678164185824958987436617892602869809172721978654971698627891954563377207651511377930904991 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3856591700045058869591634353568355717360137408027651799382790869851938245822022658538113656221638300998083812412358450775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P02AtanDown ^ 2)) * q11EdgeS003G020082P02AtanH1) = N3.frac (-3856591700045058869591634353568355717360137408027651799382790869851938245822022658538113656221638300998083812412358450775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3856591700045058869591634353568355717360137408027651799382790869851938245822022658538113656221638300998083812412358450775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1785642573814182593761960351844518873193125977022624242592264143212816863811848925219806116166913878884082814364701654458793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082P02AtanDown ^ 2)) * q11EdgeS003G020082P02AtanH1)) = N3.frac (1785642573814182593761960351844518873193125977022624242592264143212816863811848925219806116166913878884082814364701654458793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1785642573814182593761960351844518873193125977022624242592264143212816863811848925219806116166913878884082814364701654458793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1785642573814182593761960351844518873193125977022624242592264143212816863811848925219806116166913878884082814364701654458793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082P02AtanDown ^ 2)) * q11EdgeS003G020082P02AtanH1)) = q11EdgeS003G020082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P02AtanDown ^ 2) 0 5 q11EdgeS003G020082P02AtanH1 q11EdgeS003G020082P02AtanH0 q11EdgeS003G020082P02AtanH1_exact hBridge33
theorem q11EdgeS003G020082P02AtanP0_exact : (q11EdgeS003G020082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G020082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G020082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bc609ea9587ec021 : q11EdgeS003G020082P02AtanP1 = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G020082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P02AtanP1_exact : (q11EdgeS003G020082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G020082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G020082P02AtanP1 = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc609ea9587ec021
  have hBridge2 : q11EdgeS003G020082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082P02AtanDown = N3.frac (-88580863645) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-88580863645 : Int) * (-88580863645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7846569404094082686025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P02AtanDown ^ 2) = (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) := pow_two q11EdgeS003G020082P02AtanDown
  have hBridge10 : (q11EdgeS003G020082P02AtanDown ^ 2) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7846569404094082686025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7846569404094082686025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P02AtanP0 * (q11EdgeS003G020082P02AtanDown ^ 2)) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7846569404094082686025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7846569404094082686025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P02AtanP0 * (q11EdgeS003G020082P02AtanDown ^ 2)) = q11EdgeS003G020082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P02AtanDown ^ 2) 0 q11EdgeS003G020082P02AtanP0 q11EdgeS003G020082P02AtanP1 q11EdgeS003G020082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5e6d364de9f62459 : q11EdgeS003G020082P02AtanP2 = N3.frac (61568651413265367867228658310009678730300625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G020082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P02AtanP2_exact : (q11EdgeS003G020082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G020082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G020082P02AtanP2 = N3.frac (61568651413265367867228658310009678730300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5e6d364de9f62459
  have hBridge2 : q11EdgeS003G020082P02AtanP1 = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc609ea9587ec021
  have hBridge3 : q11EdgeS003G020082P02AtanDown = N3.frac (-88580863645) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-88580863645 : Int) * (-88580863645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7846569404094082686025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P02AtanDown ^ 2) = (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) := pow_two q11EdgeS003G020082P02AtanDown
  have hBridge10 : (q11EdgeS003G020082P02AtanDown ^ 2) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7846569404094082686025 : Int) * (7846569404094082686025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (61568651413265367867228658310009678730300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P02AtanP1 * (q11EdgeS003G020082P02AtanDown ^ 2)) = N3.frac (61568651413265367867228658310009678730300625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61568651413265367867228658310009678730300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (61568651413265367867228658310009678730300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P02AtanP1 * (q11EdgeS003G020082P02AtanDown ^ 2)) = q11EdgeS003G020082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P02AtanDown ^ 2) 1 q11EdgeS003G020082P02AtanP1 q11EdgeS003G020082P02AtanP2 q11EdgeS003G020082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_143f3edd79ac33c6 : q11EdgeS003G020082P02AtanP3 = N3.frac (483102696430661939339698042692350889815709099565771494355736265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G020082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P02AtanP3_exact : (q11EdgeS003G020082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G020082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G020082P02AtanP3 = N3.frac (483102696430661939339698042692350889815709099565771494355736265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_143f3edd79ac33c6
  have hBridge2 : q11EdgeS003G020082P02AtanP2 = N3.frac (61568651413265367867228658310009678730300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5e6d364de9f62459
  have hBridge3 : q11EdgeS003G020082P02AtanDown = N3.frac (-88580863645) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-88580863645 : Int) * (-88580863645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7846569404094082686025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P02AtanDown ^ 2) = (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) := pow_two q11EdgeS003G020082P02AtanDown
  have hBridge10 : (q11EdgeS003G020082P02AtanDown ^ 2) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61568651413265367867228658310009678730300625 : Int) * (7846569404094082686025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (483102696430661939339698042692350889815709099565771494355736265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P02AtanP2 * (q11EdgeS003G020082P02AtanDown ^ 2)) = N3.frac (483102696430661939339698042692350889815709099565771494355736265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (483102696430661939339698042692350889815709099565771494355736265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (483102696430661939339698042692350889815709099565771494355736265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P02AtanP2 * (q11EdgeS003G020082P02AtanDown ^ 2)) = q11EdgeS003G020082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P02AtanDown ^ 2) 2 q11EdgeS003G020082P02AtanP2 q11EdgeS003G020082P02AtanP3 q11EdgeS003G020082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c90167ed1851a224 : q11EdgeS003G020082P02AtanP4 = N3.frac (3790698836848183579996295479810300683629049713652833022594260817086707732236502875390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G020082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P02AtanP4_exact : (q11EdgeS003G020082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G020082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G020082P02AtanP4 = N3.frac (3790698836848183579996295479810300683629049713652833022594260817086707732236502875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c90167ed1851a224
  have hBridge2 : q11EdgeS003G020082P02AtanP3 = N3.frac (483102696430661939339698042692350889815709099565771494355736265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_143f3edd79ac33c6
  have hBridge3 : q11EdgeS003G020082P02AtanDown = N3.frac (-88580863645) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-88580863645 : Int) * (-88580863645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7846569404094082686025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P02AtanDown ^ 2) = (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) := pow_two q11EdgeS003G020082P02AtanDown
  have hBridge10 : (q11EdgeS003G020082P02AtanDown ^ 2) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (483102696430661939339698042692350889815709099565771494355736265625 : Int) * (7846569404094082686025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3790698836848183579996295479810300683629049713652833022594260817086707732236502875390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P02AtanP3 * (q11EdgeS003G020082P02AtanDown ^ 2)) = N3.frac (3790698836848183579996295479810300683629049713652833022594260817086707732236502875390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3790698836848183579996295479810300683629049713652833022594260817086707732236502875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3790698836848183579996295479810300683629049713652833022594260817086707732236502875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P02AtanP3 * (q11EdgeS003G020082P02AtanDown ^ 2)) = q11EdgeS003G020082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P02AtanDown ^ 2) 3 q11EdgeS003G020082P02AtanP3 q11EdgeS003G020082P02AtanP4 q11EdgeS003G020082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d7b7a2efa0822649 : q11EdgeS003G020082P02AtanP5 = N3.frac (29743981513347984200256638901571357006494104414521995414787683278465088878278096632771049344506885871103515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G020082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P02AtanP5_exact : (q11EdgeS003G020082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G020082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G020082P02AtanP5 = N3.frac (29743981513347984200256638901571357006494104414521995414787683278465088878278096632771049344506885871103515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d7b7a2efa0822649
  have hBridge2 : q11EdgeS003G020082P02AtanP4 = N3.frac (3790698836848183579996295479810300683629049713652833022594260817086707732236502875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c90167ed1851a224
  have hBridge3 : q11EdgeS003G020082P02AtanDown = N3.frac (-88580863645) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-88580863645 : Int) * (-88580863645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7846569404094082686025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P02AtanDown ^ 2) = (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) := pow_two q11EdgeS003G020082P02AtanDown
  have hBridge10 : (q11EdgeS003G020082P02AtanDown ^ 2) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3790698836848183579996295479810300683629049713652833022594260817086707732236502875390625 : Int) * (7846569404094082686025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (29743981513347984200256638901571357006494104414521995414787683278465088878278096632771049344506885871103515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P02AtanP4 * (q11EdgeS003G020082P02AtanDown ^ 2)) = N3.frac (29743981513347984200256638901571357006494104414521995414787683278465088878278096632771049344506885871103515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29743981513347984200256638901571357006494104414521995414787683278465088878278096632771049344506885871103515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (29743981513347984200256638901571357006494104414521995414787683278465088878278096632771049344506885871103515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P02AtanP4 * (q11EdgeS003G020082P02AtanDown ^ 2)) = q11EdgeS003G020082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P02AtanDown ^ 2) 4 q11EdgeS003G020082P02AtanP4 q11EdgeS003G020082P02AtanP5 q11EdgeS003G020082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fc47ab6e17a250e5 : q11EdgeS003G020082P02AtanP6 = N3.frac (233388215298576304104662874497025383492116007865744791218346364113912537722362566842915497131717594504709756821822478180820556640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G020082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P02AtanP6_exact : (q11EdgeS003G020082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G020082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G020082P02AtanP6 = N3.frac (233388215298576304104662874497025383492116007865744791218346364113912537722362566842915497131717594504709756821822478180820556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fc47ab6e17a250e5
  have hBridge2 : q11EdgeS003G020082P02AtanP5 = N3.frac (29743981513347984200256638901571357006494104414521995414787683278465088878278096632771049344506885871103515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d7b7a2efa0822649
  have hBridge3 : q11EdgeS003G020082P02AtanDown = N3.frac (-88580863645) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-88580863645 : Int) * (-88580863645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7846569404094082686025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P02AtanDown ^ 2) = (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanDown) := pow_two q11EdgeS003G020082P02AtanDown
  have hBridge10 : (q11EdgeS003G020082P02AtanDown ^ 2) = N3.frac (7846569404094082686025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29743981513347984200256638901571357006494104414521995414787683278465088878278096632771049344506885871103515625 : Int) * (7846569404094082686025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (233388215298576304104662874497025383492116007865744791218346364113912537722362566842915497131717594504709756821822478180820556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P02AtanP5 * (q11EdgeS003G020082P02AtanDown ^ 2)) = N3.frac (233388215298576304104662874497025383492116007865744791218346364113912537722362566842915497131717594504709756821822478180820556640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (233388215298576304104662874497025383492116007865744791218346364113912537722362566842915497131717594504709756821822478180820556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (233388215298576304104662874497025383492116007865744791218346364113912537722362566842915497131717594504709756821822478180820556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P02AtanP5 * (q11EdgeS003G020082P02AtanDown ^ 2)) = q11EdgeS003G020082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P02AtanDown ^ 2) 5 q11EdgeS003G020082P02AtanP5 q11EdgeS003G020082P02AtanP6 q11EdgeS003G020082P02AtanP5_exact hBridge19
def q11EdgeS003G020082P02AtanSeries : QI := ⟨((-2485864473056450733297342997792375132436896576724680239900382314130951575958105316478406381467668639904740731499951959443142422626348851538404244137568211720305 : Rat) / (9009 * 2 ^ 520)), ((-2485864473028298246818215685436346981844180144027904957751746554713332678981715431456635616438887342631082776989900030453226512098500578808322089238727730243471 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G020082P02AtanShifted : QI := ⟨((2426854895402153212855612790292132877854690653669556413215769175720579973972444985020276038355022554221537066599704648945193416285590142693339354744687741170707201166547815899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2426854895415577364534161734038768702780584617004450380674024992197692713253920341277511242845689315928475855162846935758789365934053450922851849255686433073316778069354410533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G020082P02AtanPositive : QI := ⟨((20734518083044919565438806893826629754148848196927476177213757334474924440930781311331094704854198035558200970835006158651439849525678644484251922722928511070168141662791601627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20734518083058343717191080777539606434342114225209169746577812471434042106933394097426275082774389079927498210052558621844466644517404924413069512894481906737821310328229917221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G020082P02AtanValue : QI := ⟨((1546141898457 : Rat) / 1099511627776), ((1546141898459 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fd0d664b511a0f1c : q11EdgeS003G020082P02AtanSeries.lo = N3.frac (-2485864473056450733297342997792375132436896576724680239900382314130951575958105316478406381467668639904740731499951959443142422626348851538404244137568211720305) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f17721abaa2e6b1 : q11EdgeS003G020082P02AtanSeries.hi = N3.frac (-2485864473028298246818215685436346981844180144027904957751746554713332678981715431456635616438887342631082776989900030453226512098500578808322089238727730243471) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P02AtanSeries_exact : atser q11EdgeS003G020082P02AtanRatio = q11EdgeS003G020082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G020082P02AtanRatio q11EdgeS003G020082P02AtanDown q11EdgeS003G020082P02AtanUp q11EdgeS003G020082P02AtanH0 q11EdgeS003G020082P02AtanP6 q11EdgeS003G020082P02AtanSeries
    q11EdgeS003G020082P02AtanDown_exact q11EdgeS003G020082P02AtanUp_exact q11EdgeS003G020082P02AtanH0_exact q11EdgeS003G020082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P02AtanDown = N3.frac (-88580863645) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G020082P02AtanUp = N3.frac (-22145215911) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G020082P02AtanH0 = N3.frac (1785642573814182593761960351844518873193125977022624242592264143212816863811848925219806116166913878884082814364701654458793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_394cf47e58358ec1
  have hBridge7 : q11EdgeS003G020082P02AtanP6 = N3.frac (233388215298576304104662874497025383492116007865744791218346364113912537722362566842915497131717594504709756821822478180820556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fc47ab6e17a250e5
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-88580863645 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88580863644 rfl
  have hBridge11 : q11EdgeS003G020082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-88580863645 : Int) * (1785642573814182593761960351844518873193125977022624242592264143212816863811848925219806116166913878884082814364701654458793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-158173761349740955905160637514635550546949337921948481113136751401757282829673924580235447229518428365888984540127484554720249004280485 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanH0) = N3.frac (-158173761349740955905160637514635550546949337921948481113136751401757282829673924580235447229518428365888984540127484554720249004280485) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G020082P02AtanDown) = N3.frac (88580863645) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-88580863645) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (88580863645 : Int) * (233388215298576304104662874497025383492116007865744791218346364113912537722362566842915497131717594504709756821822478180820556640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (20673729675713090556523195894514753453218962025277286817281332701956007751440517400764495785682064843469096279334965500131253381996202392578125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G020082P02AtanDown) * q11EdgeS003G020082P02AtanP6) = N3.frac (20673729675713090556523195894514753453218962025277286817281332701956007751440517400764495785682064843469096279334965500131253381996202392578125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20673729675713090556523195894514753453218962025277286817281332701956007751440517400764495785682064843469096279334965500131253381996202392578125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (20673729675713090556523195894514753453218962025277286817281332701956007751440517400764495785682064843469096279334965500131253381996202392578125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G020082P02AtanDown) * q11EdgeS003G020082P02AtanP6) / (13 : Rat)) = N3.frac (20673729675713090556523195894514753453218962025277286817281332701956007751440517400764495785682064843469096279334965500131253381996202392578125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-158173761349740955905160637514635550546949337921948481113136751401757282829673924580235447229518428365888984540127484554720249004280485 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (20673729675713090556523195894514753453218962025277286817281332701956007751440517400764495785682064843469096279334965500131253381996202392578125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2485864473056450733297342997792375132436896576724680239900382314130951575958105316478406381467668639904740731499951959443142422626348851538404244137568211720305 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanH0) - (((-q11EdgeS003G020082P02AtanDown) * q11EdgeS003G020082P02AtanP6) / (13 : Rat))) = N3.frac (-2485864473056450733297342997792375132436896576724680239900382314130951575958105316478406381467668639904740731499951959443142422626348851538404244137568211720305) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-158173761349740955905160637514635550546949337921948481113136751401757282829673924580235447229518428365888984540127484554720249004280485 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (20673729675713090556523195894514753453218962025277286817281332701956007751440517400764495785682064843469096279334965500131253381996202392578125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2485864473056422079508012459448863791287386779276394078419015279811422824030980405451662884910551180313581776158078911275699264364165669621216797401052098439055 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanH0) + (((-q11EdgeS003G020082P02AtanDown) * q11EdgeS003G020082P02AtanP6) / (13 : Rat))) = N3.frac (-2485864473056422079508012459448863791287386779276394078419015279811422824030980405451662884910551180313581776158078911275699264364165669621216797401052098439055) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-22145215911 : Int) * 1099511627776 - (-88580863645 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G020082P02AtanUp - q11EdgeS003G020082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-2485864473056422079508012459448863791287386779276394078419015279811422824030980405451662884910551180313581776158078911275699264364165669621216797401052098439055 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2485864473028298246818215685436346981844180144027904957751746554713332678981715431456635616438887342631082776989900030453226512098500578808322089238727730243471 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanH0) + (((-q11EdgeS003G020082P02AtanDown) * q11EdgeS003G020082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G020082P02AtanUp - q11EdgeS003G020082P02AtanDown)) = N3.frac (-2485864473028298246818215685436346981844180144027904957751746554713332678981715431456635616438887342631082776989900030453226512098500578808322089238727730243471) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G020082P02AtanSeries.lo = N3.frac (-2485864473056450733297342997792375132436896576724680239900382314130951575958105316478406381467668639904740731499951959443142422626348851538404244137568211720305) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd0d664b511a0f1c
  have hBridge53 : q11EdgeS003G020082P02AtanSeries.hi = N3.frac (-2485864473028298246818215685436346981844180144027904957751746554713332678981715431456635616438887342631082776989900030453226512098500578808322089238727730243471) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f17721abaa2e6b1
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-2485864473056450733297342997792375132436896576724680239900382314130951575958105316478406381467668639904740731499951959443142422626348851538404244137568211720305 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2485864473056450733297342997792375132436896576724680239900382314130951575958105316478406381467668639904740731499951959443142422626348851538404244137568211720305 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanH0) - (((-q11EdgeS003G020082P02AtanDown) * q11EdgeS003G020082P02AtanP6) / (13 : Rat))) = q11EdgeS003G020082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-2485864473028298246818215685436346981844180144027904957751746554713332678981715431456635616438887342631082776989900030453226512098500578808322089238727730243471 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2485864473028298246818215685436346981844180144027904957751746554713332678981715431456635616438887342631082776989900030453226512098500578808322089238727730243471 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G020082P02AtanDown * q11EdgeS003G020082P02AtanH0) + (((-q11EdgeS003G020082P02AtanDown) * q11EdgeS003G020082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G020082P02AtanUp - q11EdgeS003G020082P02AtanDown)) = q11EdgeS003G020082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b86394b1621f9472 : q11EdgeS003G020082P02AtanShifted.lo = N3.frac (2426854895402153212855612790292132877854690653669556413215769175720579973972444985020276038355022554221537066599704648945193416285590142693339354744687741170707201166547815899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e789e7df8410b519 : q11EdgeS003G020082P02AtanShifted.hi = N3.frac (2426854895415577364534161734038768702780584617004450380674024992197692713253920341277511242845689315928475855162846935758789365934053450922851849255686433073316778069354410533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P02AtanShifted_exact : atanS q11EdgeS003G020082P02AtanReduced = q11EdgeS003G020082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G020082P02AtanReduced q11EdgeS003G020082P02AtanRatio q11EdgeS003G020082P02AtanIndex q11EdgeS003G020082P02AtanSeries q11EdgeS003G020082P02AtanShifted
    q11EdgeS003G020082P02AtanIndex_exact q11EdgeS003G020082P02AtanRatio_exact q11EdgeS003G020082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G020082P02AtanSeries.lo = N3.frac (-2485864473056450733297342997792375132436896576724680239900382314130951575958105316478406381467668639904740731499951959443142422626348851538404244137568211720305) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd0d664b511a0f1c
  have hBridge9 : q11EdgeS003G020082P02AtanSeries.hi = N3.frac (-2485864473028298246818215685436346981844180144027904957751746554713332678981715431456635616438887342631082776989900030453226512098500578808322089238727730243471) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f17721abaa2e6b1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2485864473056450733297342997792375132436896576724680239900382314130951575958105316478406381467668639904740731499951959443142422626348851538404244137568211720305 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2426854895402153212855612790292132877854690653669556413215769175720579973972444985020276038355022554221537066599704648945193416285590142693339354744687741170707201166547815899 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G020082P02AtanSeries.lo) = N3.frac (2426854895402153212855612790292132877854690653669556413215769175720579973972444985020276038355022554221537066599704648945193416285590142693339354744687741170707201166547815899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2485864473028298246818215685436346981844180144027904957751746554713332678981715431456635616438887342631082776989900030453226512098500578808322089238727730243471 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2426854895415577364534161734038768702780584617004450380674024992197692713253920341277511242845689315928475855162846935758789365934053450922851849255686433073316778069354410533 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G020082P02AtanSeries.hi) = N3.frac (2426854895415577364534161734038768702780584617004450380674024992197692713253920341277511242845689315928475855162846935758789365934053450922851849255686433073316778069354410533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G020082P02AtanShifted.lo = N3.frac (2426854895402153212855612790292132877854690653669556413215769175720579973972444985020276038355022554221537066599704648945193416285590142693339354744687741170707201166547815899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b86394b1621f9472
  have hBridge21 : q11EdgeS003G020082P02AtanShifted.hi = N3.frac (2426854895415577364534161734038768702780584617004450380674024992197692713253920341277511242845689315928475855162846935758789365934053450922851849255686433073316778069354410533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e789e7df8410b519
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2426854895402153212855612790292132877854690653669556413215769175720579973972444985020276038355022554221537066599704648945193416285590142693339354744687741170707201166547815899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2426854895402153212855612790292132877854690653669556413215769175720579973972444985020276038355022554221537066599704648945193416285590142693339354744687741170707201166547815899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G020082P02AtanSeries.lo) = q11EdgeS003G020082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2426854895415577364534161734038768702780584617004450380674024992197692713253920341277511242845689315928475855162846935758789365934053450922851849255686433073316778069354410533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2426854895415577364534161734038768702780584617004450380674024992197692713253920341277511242845689315928475855162846935758789365934053450922851849255686433073316778069354410533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G020082P02AtanSeries.hi) = q11EdgeS003G020082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G020082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b7f2aa7e069a442a : q11EdgeS003G020082P02AtanPositive.lo = N3.frac (20734518083044919565438806893826629754148848196927476177213757334474924440930781311331094704854198035558200970835006158651439849525678644484251922722928511070168141662791601627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d88fa57a79dbdee3 : q11EdgeS003G020082P02AtanPositive.hi = N3.frac (20734518083058343717191080777539606434342114225209169746577812471434042106933394097426275082774389079927498210052558621844466644517404924413069512894481906737821310328229917221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P02AtanPositive_exact : atanP q11EdgeS003G020082P02AtanMagnitude = q11EdgeS003G020082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G020082P02AtanMagnitude q11EdgeS003G020082P02AtanReduced q11EdgeS003G020082P02AtanShifted q11EdgeS003G020082P02AtanPositive
    q11EdgeS003G020082P02AtanReduced_exact q11EdgeS003G020082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P02AtanMagnitude = N3.frac (2367661004019794544269) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (1 : Int) * 393247049725000000000 < (2367661004019794544269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1974413954294794544268 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G020082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G020082P02AtanShifted.lo = N3.frac (2426854895402153212855612790292132877854690653669556413215769175720579973972444985020276038355022554221537066599704648945193416285590142693339354744687741170707201166547815899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b86394b1621f9472
  have hBridge24 : q11EdgeS003G020082P02AtanShifted.hi = N3.frac (2426854895415577364534161734038768702780584617004450380674024992197692713253920341277511242845689315928475855162846935758789365934053450922851849255686433073316778069354410533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e789e7df8410b519
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2426854895415577364534161734038768702780584617004450380674024992197692713253920341277511242845689315928475855162846935758789365934053450922851849255686433073316778069354410533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20734518083044919565438806893826629754148848196927476177213757334474924440930781311331094704854198035558200970835006158651439849525678644484251922722928511070168141662791601627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082P02AtanShifted.hi) = N3.frac (20734518083044919565438806893826629754148848196927476177213757334474924440930781311331094704854198035558200970835006158651439849525678644484251922722928511070168141662791601627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2426854895402153212855612790292132877854690653669556413215769175720579973972444985020276038355022554221537066599704648945193416285590142693339354744687741170707201166547815899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20734518083058343717191080777539606434342114225209169746577812471434042106933394097426275082774389079927498210052558621844466644517404924413069512894481906737821310328229917221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082P02AtanShifted.lo) = N3.frac (20734518083058343717191080777539606434342114225209169746577812471434042106933394097426275082774389079927498210052558621844466644517404924413069512894481906737821310328229917221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G020082P02AtanPositive.lo = N3.frac (20734518083044919565438806893826629754148848196927476177213757334474924440930781311331094704854198035558200970835006158651439849525678644484251922722928511070168141662791601627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7f2aa7e069a442a
  have hBridge46 : q11EdgeS003G020082P02AtanPositive.hi = N3.frac (20734518083058343717191080777539606434342114225209169746577812471434042106933394097426275082774389079927498210052558621844466644517404924413069512894481906737821310328229917221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d88fa57a79dbdee3
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20734518083044919565438806893826629754148848196927476177213757334474924440930781311331094704854198035558200970835006158651439849525678644484251922722928511070168141662791601627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20734518083044919565438806893826629754148848196927476177213757334474924440930781311331094704854198035558200970835006158651439849525678644484251922722928511070168141662791601627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082P02AtanShifted.hi) = q11EdgeS003G020082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20734518083058343717191080777539606434342114225209169746577812471434042106933394097426275082774389079927498210052558621844466644517404924413069512894481906737821310328229917221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20734518083058343717191080777539606434342114225209169746577812471434042106933394097426275082774389079927498210052558621844466644517404924413069512894481906737821310328229917221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082P02AtanShifted.lo) = q11EdgeS003G020082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G020082P02AtanValue_exact : atanI q11EdgeS003G020082P02AtanArgument = q11EdgeS003G020082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G020082P02AtanArgument q11EdgeS003G020082P02AtanMagnitude q11EdgeS003G020082P02AtanPositive q11EdgeS003G020082P02AtanValue
    q11EdgeS003G020082P02AtanMagnitude_exact q11EdgeS003G020082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P02AtanArgument = N3.frac (2367661004019794544269) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (0 : Int) * 393247049725000000000 ≤ (2367661004019794544269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2367661004019794544269 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G020082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082P02AtanPositive.lo = N3.frac (20734518083044919565438806893826629754148848196927476177213757334474924440930781311331094704854198035558200970835006158651439849525678644484251922722928511070168141662791601627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7f2aa7e069a442a
  have hBridge10 : q11EdgeS003G020082P02AtanPositive.hi = N3.frac (20734518083058343717191080777539606434342114225209169746577812471434042106933394097426275082774389079927498210052558621844466644517404924413069512894481906737821310328229917221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d88fa57a79dbdee3
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1546141898457 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20734518083044919565438806893826629754148848196927476177213757334474924440930781311331094704854198035558200970835006158651439849525678644484251922722928511070168141662791601627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2305929391470554308040247127395440777719592178441367121145393861452542173134726648872745448973881393547343790820743505323002110812107303245698319744897449672957197164899991552 rfl
  have hInt13 : (20734518083044919565438806893826629754148848196927476177213757334474924440930781311331094704854198035558200970835006158651439849525678644484251922722928511070168141662791601627 : Int) * 1099511627776 < ((1546141898457 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12439058601797616745434165861964479603440271917959618223082092106136492512770129883598944681908153882338825277831850834538017021298833449763020032781446742327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G020082P02AtanPositive.lo) = N3.frac (1546141898457) 1099511627776 := root129_rdn_cert (1546141898457 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1546141898459 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20734518083058343717191080777539606434342114225209169746577812471434042106933394097426275082774389079927498210052558621844466644517404924413069512894481906737821310328229917221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2320952342857083845194158551662029426367076795544210559051991605114186995772146311765159929475292886935148118211367019199189475472432530743313128260075046813317128443444330495 rfl
  have hInt17 : (20734518083058343717191080777539606434342114225209169746577812471434042106933394097426275082774389079927498210052558621844466644517404924413069512894481906737821310328229917221 : Int) * 1099511627776 ≤ (1546141898459 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12424035650411087208280254437697890954792787300856774785175494362474847690132710220706530201406742388951020950441227320661829656638508222265405224266269145186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G020082P02AtanPositive.hi) = N3.frac (1546141898459) 1099511627776 := root129_rup_cert (1546141898459 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G020082P02AtanValue.lo = N3.frac (1546141898457) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G020082P02AtanValue.hi = N3.frac (1546141898459) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1546141898457 : Int) * 1099511627776 = (1546141898457 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G020082P02AtanPositive.lo) = q11EdgeS003G020082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1546141898459 : Int) * 1099511627776 = (1546141898459 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G020082P02AtanPositive.hi) = q11EdgeS003G020082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G020082P02 : EV := ⟨⟨((-271394092249 : Rat) / 1099511627776), ((-135697046123 : Rat) / 549755813888)⟩, ⟨((348362779775 : Rat) / 549755813888), ((696725559551 : Rat) / 1099511627776)⟩, ⟨((1546141898457 : Rat) / 1099511627776), ((1546141898459 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G020082P02AtU_exact : edge q11EdgeS003G020082P02U q11EdgeS003G020082Y = q11EdgeS003G020082P02 := by
  refine q11Edge082_exact q11EdgeS003G020082P02U q11EdgeS003G020082Y q11EdgeS003G020082P02LogArgument q11EdgeS003G020082P02AtanArgument q11EdgeS003G020082P02LogValue q11EdgeS003G020082P02AtanValue q11EdgeS003G020082P02
    q11EdgeS003G020082P02LogArgument_exact q11EdgeS003G020082P02AtanArgument_exact q11EdgeS003G020082P02LogValue_exact q11EdgeS003G020082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P02U = N3.frac (2367661004019794544269) (1273591196524462405000) := rfl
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
  have hInt18 : (0 : Int) * 1273591196524462405000 ≤ (2367661004019794544269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2367661004019794544269 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G020082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254718239304892481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254718239304892480 rfl
  have hInt22 : (0 : Int) * 254718239304892481 ≤ (78649409945000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78649409945000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G020082P02LogValue.lo = N3.frac (348362779775) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G020082P02LogValue.hi = N3.frac (696725559551) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (348362779775 : Int) * (549755813888 : Int) = (348362779775 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P02LogValue.lo) = N3.frac (348362779775) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (696725559551 : Int) * (1099511627776 : Int) = (696725559551 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P02LogValue.hi) = N3.frac (696725559551) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G020082P02AtanValue.lo = N3.frac (1546141898457) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G020082P02AtanValue.hi = N3.frac (1546141898459) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((348362779775 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-201393034113 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P02LogValue.lo) - (1 : Rat)) = N3.frac (-201393034113) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (700164164805897586362432880640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2367661004019794544269 : Int) * (-201393034113 : Int) * (700164164805897586362432880640000 : Int) = (-476830433350578312781218005648397 : Int) * 1273591196524462405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P02LogValue.lo) - (1 : Rat))) = N3.frac (-476830433350578312781218005648397) (700164164805897586362432880640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (78649409945000000 : Int) * (1546141898457 : Int) * (4376026030036859914765205504 : Int) = (1900049187576330561794765625 : Int) * 254718239304892481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G020082Y * q11EdgeS003G020082P02AtanValue.lo) = N3.frac (1900049187576330561794765625) (4376026030036859914765205504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (700164164805897586362432880640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (700164164805897586362432880640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-476830433350578312781218005648397 : Int) * 4376026030036859914765205504 + (1900049187576330561794765625 : Int) * 700164164805897586362432880640000) * (700164164805897586362432880640000 : Int) = (-172822563338365422894055505648397 : Int) * 700164164805897586362432880640000 * 4376026030036859914765205504 := rfl
  have hBridge57 : ((q11EdgeS003G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P02AtanValue.lo)) = N3.frac (-172822563338365422894055505648397) (700164164805897586362432880640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((696725559551 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-402786068225 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P02LogValue.hi) - (1 : Rat)) = N3.frac (-402786068225) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (56013133184471806908994630451200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2367661004019794544269 : Int) * (-402786068225 : Int) * (56013133184471806908994630451200 : Int) = (-38146434667951558582336648670101 : Int) * 1273591196524462405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P02LogValue.hi) - (1 : Rat))) = N3.frac (-38146434667951558582336648670101) (56013133184471806908994630451200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (78649409945000000 : Int) * (1546141898459 : Int) * (4376026030036859914765205504 : Int) = (1900049187578788355855546875 : Int) * 254718239304892481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G020082Y * q11EdgeS003G020082P02AtanValue.hi) = N3.frac (1900049187578788355855546875) (4376026030036859914765205504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (56013133184471806908994630451200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (56013133184471806908994630451200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-38146434667951558582336648670101 : Int) * 4376026030036859914765205504 + (1900049187578788355855546875 : Int) * 56013133184471806908994630451200) * (56013133184471806908994630451200 : Int) = (-13825805066943067627385648670101 : Int) * 56013133184471806908994630451200 * 4376026030036859914765205504 := rfl
  have hBridge77 : ((q11EdgeS003G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P02AtanValue.hi)) = N3.frac (-13825805066943067627385648670101) (56013133184471806908994630451200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (700164164805897586362432880640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-271394092249 : Int) * 700164164805897586362432880640000 ≤ (-172822563338365422894055505648397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188781935134967746919218364284928 rfl
  have hInt80 : (-172822563338365422894055505648397 : Int) * 1099511627776 < ((-271394092249 : Int)+1) * 700164164805897586362432880640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 511382229670929839443214516355071 rfl
  have hBridge81 : (rdn ((q11EdgeS003G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P02AtanValue.lo))) = N3.frac (-271394092249) 1099511627776 := root129_rdn_cert (-271394092249 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (56013133184471806908994630451200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-271394092246 : Int)-1) * 56013133184471806908994630451200 < (-13825805066943067627385648670101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41797496924815866136247899521023 rfl
  have hInt84 : (-13825805066943067627385648670101 : Int) * 1099511627776 ≤ (-271394092246 : Int) * 56013133184471806908994630451200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14215636259655940772746730930176 rfl
  have hBridge85 : (rup ((q11EdgeS003G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P02AtanValue.hi))) = N3.frac (-271394092246) 1099511627776 := root129_rup_cert (-271394092246 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G020082P02.g.lo = N3.frac (-271394092249) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-271394092249 : Int) * 1099511627776 = (-271394092249 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P02AtanValue.lo))) = q11EdgeS003G020082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G020082P02.g.hi = N3.frac (-135697046123) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-271394092246 : Int) * 549755813888 = (-135697046123 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P02AtanValue.hi))) = q11EdgeS003G020082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G020082P02.l.lo = N3.frac (348362779775) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (348362779775 : Int) * 549755813888 = (348362779775 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P02LogValue.lo) = q11EdgeS003G020082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G020082P02.l.hi = N3.frac (696725559551) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (696725559551 : Int) * 1099511627776 = (696725559551 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P02LogValue.hi) = q11EdgeS003G020082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G020082P02.a.lo = N3.frac (1546141898457) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1546141898457 : Int) * 1099511627776 = (1546141898457 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G020082P02AtanValue.lo = q11EdgeS003G020082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G020082P02.a.hi = N3.frac (1546141898459) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1546141898459 : Int) * 1099511627776 = (1546141898459 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G020082P02AtanValue.hi = q11EdgeS003G020082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G020082P02_exact : edge (q11EdgeS003G020082X - pinnedEdge 2) q11EdgeS003G020082Y = q11EdgeS003G020082P02 := by
  rw [q11EdgeS003G020082P02U_exact]
  exact q11EdgeS003G020082P02AtU_exact

end Li2Lean.P0.Q11Data
end
