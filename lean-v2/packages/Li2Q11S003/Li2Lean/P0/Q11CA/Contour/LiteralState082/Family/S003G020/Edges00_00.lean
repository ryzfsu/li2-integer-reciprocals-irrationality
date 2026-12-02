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
def q11EdgeS003G020082P00U : Rat := ((2686058803150910145519 : Rat) / 1273591196524462405000)
def q11EdgeS003G020082P00LogArgument : Rat := ((7369555136101916481265040779534565755779361 : Rat) / 1622034535864611819557033574258384025000000)
def q11EdgeS003G020082P00AtanArgument : Rat := ((2686058803150910145519 : Rat) / 393247049725000000000)
theorem q11EdgeS003G020082P00U_exact : q11EdgeS003G020082X - pinnedEdge 0 = q11EdgeS003G020082P00U := by
  have hBridge1 : q11EdgeS003G020082X = N3.frac (3004456602282025746769) (1273591196524462405000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004456602282025746769 : Int) * 32 - (8 : Int) * 1273591196524462405000) * (1273591196524462405000 : Int) = (2686058803150910145519 : Int) * 1273591196524462405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G020082X - pinnedEdge 0) = N3.frac (2686058803150910145519) (1273591196524462405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G020082P00U = N3.frac (2686058803150910145519) (1273591196524462405000) := rfl
  have hInt9 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2686058803150910145519 : Int) * 1273591196524462405000 = (2686058803150910145519 : Int) * 1273591196524462405000 := rfl
  have hBridge12 : (q11EdgeS003G020082X - pinnedEdge 0) = q11EdgeS003G020082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G020082P00LogArgument_exact : q11EdgeS003G020082P00U ^ 2 + q11EdgeS003G020082Y ^ 2 = q11EdgeS003G020082P00LogArgument := by
  have hBridge1 : q11EdgeS003G020082P00U = N3.frac (2686058803150910145519) (1273591196524462405000) := rfl
  have hInt2 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2686058803150910145519 : Int) * (2686058803150910145519 : Int) * (1622034535864611819557033574258384025000000 : Int) = (7214911893984499858689415779534565755779361 : Int) * 1273591196524462405000 * 1273591196524462405000 := rfl
  have hBridge6 : (q11EdgeS003G020082P00U * q11EdgeS003G020082P00U) = N3.frac (7214911893984499858689415779534565755779361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P00U ^ 2) = (q11EdgeS003G020082P00U * q11EdgeS003G020082P00U) := pow_two q11EdgeS003G020082P00U
  have hBridge8 : (q11EdgeS003G020082P00U ^ 2) = N3.frac (7214911893984499858689415779534565755779361) (1622034535864611819557033574258384025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7214911893984499858689415779534565755779361 : Int) * 64881381434584472782281342970335361 + (6185729684696664903025000000000000 : Int) * 1622034535864611819557033574258384025000000) * (1622034535864611819557033574258384025000000 : Int) = (7369555136101916481265040779534565755779361 : Int) * 1622034535864611819557033574258384025000000 * 64881381434584472782281342970335361 := rfl
  have hBridge21 : ((q11EdgeS003G020082P00U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = N3.frac (7369555136101916481265040779534565755779361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G020082P00LogArgument = N3.frac (7369555136101916481265040779534565755779361) (1622034535864611819557033574258384025000000) := rfl
  have hInt23 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7369555136101916481265040779534565755779361 : Int) * 1622034535864611819557033574258384025000000 = (7369555136101916481265040779534565755779361 : Int) * 1622034535864611819557033574258384025000000 := rfl
  have hBridge26 : ((q11EdgeS003G020082P00U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = q11EdgeS003G020082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G020082P00AtanArgument_exact : q11EdgeS003G020082P00U / q11EdgeS003G020082Y = q11EdgeS003G020082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G020082P00U = N3.frac (2686058803150910145519) (1273591196524462405000) := rfl
  have hBridge2 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78649409945000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2686058803150910145519 : Int) * 254718239304892481 * (393247049725000000000 : Int) = (2686058803150910145519 : Int) * 1273591196524462405000 * (78649409945000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G020082P00U / q11EdgeS003G020082Y) = N3.frac (2686058803150910145519) (393247049725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G020082P00AtanArgument = N3.frac (2686058803150910145519) (393247049725000000000) := rfl
  have hInt10 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2686058803150910145519 : Int) * 393247049725000000000 = (2686058803150910145519 : Int) * 393247049725000000000 := rfl
  have hBridge13 : (q11EdgeS003G020082P00U / q11EdgeS003G020082Y) = q11EdgeS003G020082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G020082P00LogK : Int := 2
def q11EdgeS003G020082P00LogDown : Rat := ((1248880862971 : Rat) / 1099511627776)
def q11EdgeS003G020082P00LogUp : Rat := ((312220215743 : Rat) / 274877906944)
def q11EdgeS003G020082P00LogY : Rat := ((149369235195 : Rat) / 2348392490747)
theorem q11EdgeS003G020082P00LogK_exact : logRed q11EdgeS003G020082P00LogArgument = q11EdgeS003G020082P00LogK := by
  have hBridge1 : q11EdgeS003G020082P00LogArgument = N3.frac (7369555136101916481265040779534565755779361) (1622034535864611819557033574258384025000000) := rfl
  have hInt2 : (1622034535864611819557033574258384025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-243008265329783514309002470641681355065759 : Int) * 7369555136101916481265040779534565755779361 + (1104084265950428159556467229652959596271058 : Int) * 1622034535864611819557033574258384025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G020082P00LogArgument.num = (7369555136101916481265040779534565755779361 : Int) ∧ q11EdgeS003G020082P00LogArgument.den = (1622034535864611819557033574258384025000000 : Nat) := N3.canonical hInt2 (-243008265329783514309002470641681355065759) (1104084265950428159556467229652959596271058) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7369555136101916481265040779534565755779361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7369555136101916481265040779534565755779361 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7369555136101916481265040779534565755779361 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (7369555136101916481265040779534565755779361 : Int) * 1 * (6488138143458447278228134297033536100000000 : Int) = (7369555136101916481265040779534565755779361 : Int) * 1622034535864611819557033574258384025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G020082P00LogArgument / pow2z (2 : Int)) = N3.frac (7369555136101916481265040779534565755779361) (6488138143458447278228134297033536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (7369555136101916481265040779534565755779361 : Int) * 3 ≤ (4 : Int) * 6488138143458447278228134297033536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3843887165528039669117414849530447132661917 rfl
  have hBridge42 : (q11EdgeS003G020082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6488138143458447278228134297033536100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6488138143458447278228134297033536099999999 rfl
  have hInt45 : (2 : Int) * 6488138143458447278228134297033536100000000 ≤ (7369555136101916481265040779534565755779361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9132389121388854887338853744536625067338083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G020082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G020082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G020082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7369555136101916481265040779534565755779361 : Int) - (Nat.log2 1622034535864611819557033574258384025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G020082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G020082P00LogDown_exact : rdn (q11EdgeS003G020082P00LogArgument / pow2z q11EdgeS003G020082P00LogK) = q11EdgeS003G020082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G020082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G020082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P00LogArgument = N3.frac (7369555136101916481265040779534565755779361) (1622034535864611819557033574258384025000000) := rfl
  have hInt10 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6488138143458447278228134297033536100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7369555136101916481265040779534565755779361 : Int) * 1 * (6488138143458447278228134297033536100000000 : Int) = (7369555136101916481265040779534565755779361 : Int) * 1622034535864611819557033574258384025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P00LogArgument / pow2z q11EdgeS003G020082P00LogK) = N3.frac (7369555136101916481265040779534565755779361) (6488138143458447278228134297033536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6488138143458447278228134297033536100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1248880862971 : Int) * 6488138143458447278228134297033536100000000 ≤ (7369555136101916481265040779534565755779361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2951978435668694498545331898591139515131136 rfl
  have hInt18 : (7369555136101916481265040779534565755779361 : Int) * 1099511627776 < ((1248880862971 : Int)+1) * 6488138143458447278228134297033536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3536159707789752779682802398442396584868863 rfl
  have hBridge19 : (rdn (q11EdgeS003G020082P00LogArgument / pow2z q11EdgeS003G020082P00LogK)) = N3.frac (1248880862971) 1099511627776 := root129_rdn_cert (1248880862971 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082P00LogDown = N3.frac (1248880862971) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1248880862971 : Int) * 1099511627776 = (1248880862971 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G020082P00LogArgument / pow2z q11EdgeS003G020082P00LogK)) = q11EdgeS003G020082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082P00LogUp_exact : rup (q11EdgeS003G020082P00LogArgument / pow2z q11EdgeS003G020082P00LogK) = q11EdgeS003G020082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G020082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G020082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P00LogArgument = N3.frac (7369555136101916481265040779534565755779361) (1622034535864611819557033574258384025000000) := rfl
  have hInt10 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6488138143458447278228134297033536100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7369555136101916481265040779534565755779361 : Int) * 1 * (6488138143458447278228134297033536100000000 : Int) = (7369555136101916481265040779534565755779361 : Int) * 1622034535864611819557033574258384025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P00LogArgument / pow2z q11EdgeS003G020082P00LogK) = N3.frac (7369555136101916481265040779534565755779361) (6488138143458447278228134297033536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6488138143458447278228134297033536100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1248880862972 : Int)-1) * 6488138143458447278228134297033536100000000 < (7369555136101916481265040779534565755779361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2951978435668694498545331898591139515131135 rfl
  have hInt18 : (7369555136101916481265040779534565755779361 : Int) * 1099511627776 ≤ (1248880862972 : Int) * 6488138143458447278228134297033536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3536159707789752779682802398442396584868864 rfl
  have hBridge19 : (rup (q11EdgeS003G020082P00LogArgument / pow2z q11EdgeS003G020082P00LogK)) = N3.frac (1248880862972) 1099511627776 := root129_rup_cert (1248880862972 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082P00LogUp = N3.frac (312220215743) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1248880862972 : Int) * 274877906944 = (312220215743 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G020082P00LogArgument / pow2z q11EdgeS003G020082P00LogK)) = q11EdgeS003G020082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082P00LogY_exact : logCoordinate q11EdgeS003G020082P00LogDown = q11EdgeS003G020082P00LogY := by
  have hBridge1 : q11EdgeS003G020082P00LogDown = N3.frac (1248880862971) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1248880862971 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (149369235195 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G020082P00LogDown - (1 : Rat)) = N3.frac (149369235195) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1248880862971 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2348392490747 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G020082P00LogDown + (1 : Rat)) = N3.frac (2348392490747) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (149369235195 : Int) * 1099511627776 * (2348392490747 : Int) = (149369235195 : Int) * 1099511627776 * (2348392490747 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G020082P00LogDown - (1 : Rat)) / (q11EdgeS003G020082P00LogDown + (1 : Rat))) = N3.frac (149369235195) (2348392490747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G020082P00LogDown = ((q11EdgeS003G020082P00LogDown - (1 : Rat)) / (q11EdgeS003G020082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G020082P00LogDown = N3.frac (149369235195) (2348392490747) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G020082P00LogY = N3.frac (149369235195) (2348392490747) := rfl
  have hInt23 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149369235195 : Int) * 2348392490747 = (149369235195 : Int) * 2348392490747 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G020082P00LogDown = q11EdgeS003G020082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G020082P00LogH0 : Rat := ((393354608199039033870353914300221895594519079042128907069534562721242506139524845006046819408124298333088916998230413574114748 : Rat) / 392823585354935122952780430821214122715664345515838191213477769161492126354735075718694798625610456177568321110862202783276773)
def q11EdgeS003G020082P00LogH1 : Rat := ((71402290643286071909103695590548212608822904576218427307909912700014438209282292133330102065934928717 : Rat) / 213686676221570218578349022932536801496010268463865985956542470515657363289676640798276372622147843591)
def q11EdgeS003G020082P00LogH2 : Rat := ((12953047112539910597101598723714332783795467572519953428016124267861131143008 : Rat) / 64578035220122143094207982047990458492099678484357019346270490290374197270665)
def q11EdgeS003G020082P00LogH3 : Rat := ((335617281946772370621074488672309228672556680997191 : Rat) / 2341927558590779499073202724305458690269262284554237)
def q11EdgeS003G020082P00LogH4 : Rat := ((60865220712370536326990324 : Rat) / 545979781769092949581182891)
def q11EdgeS003G020082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082P00LogP1 : Rat := ((22311168422739226688025 : Rat) / 5514947290596898480618009)
def q11EdgeS003G020082P00LogP2 : Rat := ((497788236387835992361672507189388410678400625 : Rat) / 30414643618062071416535100315655307665834575124081)
def q11EdgeS003G020082P00LogP3 : Rat := ((11106237180907336087017566635539859047260009218216176387422840015625 : Rat) / 167735156415901670374566187137637554524934229829498751548754520234738174729)
def q11EdgeS003G020082P00LogP4 : Rat := ((247793128286112085140469619698169245081543395554275010350063419687524281883739908000390625 : Rat) / 925050546413723889949562869837821651497879950060025913231785586647867373548383726399464816546094561)
def q11EdgeS003G020082P00LogP5 : Rat := ((5528554219188874228676917794562459005937518773110739643376957360060724842907038665948184036456490712125009765625 : Rat) / 5101605004609547051334810789885897697606030461244651833941269729370027614996559424918114267865070859448939235206002633549049)
def q11EdgeS003G020082P00LogP6 : Rat := ((123348504318568531969603686536324933098982273280619542853108425987358945933377768803739138968422042784832717885392465772563750244140625 : Rat) / 28135082697866999294851075084067963011848483970481775629938372380280369548523629764903825675752511846565090850240406859508195811279060835102534223441)
theorem q11EdgeS003G020082P00LogH6_exact : hsum (q11EdgeS003G020082P00LogY ^ 2) 6 0 = q11EdgeS003G020082P00LogH6 := by
  have hBridge1 : q11EdgeS003G020082P00LogY = N3.frac (149369235195) (2348392490747) := rfl
  have hInt2 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (149369235195 : Int) * (149369235195 : Int) * (5514947290596898480618009 : Int) = (22311168422739226688025 : Int) * 2348392490747 * 2348392490747 := rfl
  have hBridge6 : (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) = N3.frac (22311168422739226688025) (5514947290596898480618009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P00LogY ^ 2) = (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) := pow_two q11EdgeS003G020082P00LogY
  have hBridge8 : (q11EdgeS003G020082P00LogY ^ 2) = N3.frac (22311168422739226688025) (5514947290596898480618009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G020082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G020082P00LogH5_exact : hsum (q11EdgeS003G020082P00LogY ^ 2) 5 1 = q11EdgeS003G020082P00LogH5 := by
  have hBridge1 : q11EdgeS003G020082P00LogY = N3.frac (149369235195) (2348392490747) := rfl
  have hInt2 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (149369235195 : Int) * (149369235195 : Int) * (5514947290596898480618009 : Int) = (22311168422739226688025 : Int) * 2348392490747 * 2348392490747 := rfl
  have hBridge6 : (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) = N3.frac (22311168422739226688025) (5514947290596898480618009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P00LogY ^ 2) = (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) := pow_two q11EdgeS003G020082P00LogY
  have hBridge8 : (q11EdgeS003G020082P00LogY ^ 2) = N3.frac (22311168422739226688025) (5514947290596898480618009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22311168422739226688025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5514947290596898480618009 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G020082P00LogY ^ 2) * q11EdgeS003G020082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082P00LogY ^ 2) * q11EdgeS003G020082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082P00LogY ^ 2) * q11EdgeS003G020082P00LogH6)) = q11EdgeS003G020082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P00LogY ^ 2) 5 0 q11EdgeS003G020082P00LogH6 q11EdgeS003G020082P00LogH5 q11EdgeS003G020082P00LogH6_exact hBridge32
theorem q11EdgeS003G020082P00LogH4_exact : hsum (q11EdgeS003G020082P00LogY ^ 2) 4 2 = q11EdgeS003G020082P00LogH4 := by
  have hBridge1 : q11EdgeS003G020082P00LogY = N3.frac (149369235195) (2348392490747) := rfl
  have hInt2 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (149369235195 : Int) * (149369235195 : Int) * (5514947290596898480618009 : Int) = (22311168422739226688025 : Int) * 2348392490747 * 2348392490747 := rfl
  have hBridge6 : (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) = N3.frac (22311168422739226688025) (5514947290596898480618009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P00LogY ^ 2) = (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) := pow_two q11EdgeS003G020082P00LogY
  have hBridge8 : (q11EdgeS003G020082P00LogY ^ 2) = N3.frac (22311168422739226688025) (5514947290596898480618009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P00LogH4 = N3.frac (60865220712370536326990324) (545979781769092949581182891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60664420196565883286798099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22311168422739226688025 : Int) * (1 : Int) * (60664420196565883286798099 : Int) = (22311168422739226688025 : Int) * 5514947290596898480618009 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G020082P00LogY ^ 2) * q11EdgeS003G020082P00LogH5) = N3.frac (22311168422739226688025) (60664420196565883286798099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60664420196565883286798099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (545979781769092949581182891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60664420196565883286798099 + (22311168422739226688025 : Int) * 9) * (545979781769092949581182891 : Int) = (60865220712370536326990324 : Int) * 9 * 60664420196565883286798099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082P00LogY ^ 2) * q11EdgeS003G020082P00LogH5)) = N3.frac (60865220712370536326990324) (545979781769092949581182891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (545979781769092949581182891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (545979781769092949581182891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60865220712370536326990324 : Int) * 545979781769092949581182891 = (60865220712370536326990324 : Int) * 545979781769092949581182891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082P00LogY ^ 2) * q11EdgeS003G020082P00LogH5)) = q11EdgeS003G020082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P00LogY ^ 2) 4 1 q11EdgeS003G020082P00LogH5 q11EdgeS003G020082P00LogH4 q11EdgeS003G020082P00LogH5_exact hBridge32
theorem q11EdgeS003G020082P00LogH3_exact : hsum (q11EdgeS003G020082P00LogY ^ 2) 3 3 = q11EdgeS003G020082P00LogH3 := by
  have hBridge1 : q11EdgeS003G020082P00LogY = N3.frac (149369235195) (2348392490747) := rfl
  have hInt2 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (149369235195 : Int) * (149369235195 : Int) * (5514947290596898480618009 : Int) = (22311168422739226688025 : Int) * 2348392490747 * 2348392490747 := rfl
  have hBridge6 : (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) = N3.frac (22311168422739226688025) (5514947290596898480618009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P00LogY ^ 2) = (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) := pow_two q11EdgeS003G020082P00LogY
  have hBridge8 : (q11EdgeS003G020082P00LogY ^ 2) = N3.frac (22311168422739226688025) (5514947290596898480618009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P00LogH3 = N3.frac (335617281946772370621074488672309228672556680997191) (2341927558590779499073202724305458690269262284554237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P00LogH4 = N3.frac (60865220712370536326990324) (545979781769092949581182891) := rfl
  have hInt19 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (545979781769092949581182891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (334561079798682785581886103472208384324180326364891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22311168422739226688025 : Int) * (60865220712370536326990324 : Int) * (334561079798682785581886103472208384324180326364891 : Int) = (150886021155655005598340742871549192625193518900 : Int) * 5514947290596898480618009 * 545979781769092949581182891 := rfl
  have hBridge23 : ((q11EdgeS003G020082P00LogY ^ 2) * q11EdgeS003G020082P00LogH4) = N3.frac (150886021155655005598340742871549192625193518900) (334561079798682785581886103472208384324180326364891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (334561079798682785581886103472208384324180326364891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2341927558590779499073202724305458690269262284554237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 334561079798682785581886103472208384324180326364891 + (150886021155655005598340742871549192625193518900 : Int) * 7) * (2341927558590779499073202724305458690269262284554237 : Int) = (335617281946772370621074488672309228672556680997191 : Int) * 7 * 334561079798682785581886103472208384324180326364891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082P00LogY ^ 2) * q11EdgeS003G020082P00LogH4)) = N3.frac (335617281946772370621074488672309228672556680997191) (2341927558590779499073202724305458690269262284554237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2341927558590779499073202724305458690269262284554237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2341927558590779499073202724305458690269262284554237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (335617281946772370621074488672309228672556680997191 : Int) * 2341927558590779499073202724305458690269262284554237 = (335617281946772370621074488672309228672556680997191 : Int) * 2341927558590779499073202724305458690269262284554237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082P00LogY ^ 2) * q11EdgeS003G020082P00LogH4)) = q11EdgeS003G020082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P00LogY ^ 2) 3 2 q11EdgeS003G020082P00LogH4 q11EdgeS003G020082P00LogH3 q11EdgeS003G020082P00LogH4_exact hBridge32
theorem q11EdgeS003G020082P00LogH2_exact : hsum (q11EdgeS003G020082P00LogY ^ 2) 2 4 = q11EdgeS003G020082P00LogH2 := by
  have hBridge1 : q11EdgeS003G020082P00LogY = N3.frac (149369235195) (2348392490747) := rfl
  have hInt2 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (149369235195 : Int) * (149369235195 : Int) * (5514947290596898480618009 : Int) = (22311168422739226688025 : Int) * 2348392490747 * 2348392490747 := rfl
  have hBridge6 : (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) = N3.frac (22311168422739226688025) (5514947290596898480618009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P00LogY ^ 2) = (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) := pow_two q11EdgeS003G020082P00LogY
  have hBridge8 : (q11EdgeS003G020082P00LogY ^ 2) = N3.frac (22311168422739226688025) (5514947290596898480618009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P00LogH2 = N3.frac (12953047112539910597101598723714332783795467572519953428016124267861131143008) (64578035220122143094207982047990458492099678484357019346270490290374197270665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P00LogH3 = N3.frac (335617281946772370621074488672309228672556680997191) (2341927558590779499073202724305458690269262284554237) := rfl
  have hInt19 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2341927558590779499073202724305458690269262284554237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12915607044024428618841596409598091698419935696871403869254098058074839454133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22311168422739226688025 : Int) * (335617281946772370621074488672309228672556680997191 : Int) * (12915607044024428618841596409598091698419935696871403869254098058074839454133 : Int) = (7488013703096395652000462823248217075106375129709911752405241957258337775 : Int) * 5514947290596898480618009 * 2341927558590779499073202724305458690269262284554237 := rfl
  have hBridge23 : ((q11EdgeS003G020082P00LogY ^ 2) * q11EdgeS003G020082P00LogH3) = N3.frac (7488013703096395652000462823248217075106375129709911752405241957258337775) (12915607044024428618841596409598091698419935696871403869254098058074839454133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12915607044024428618841596409598091698419935696871403869254098058074839454133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64578035220122143094207982047990458492099678484357019346270490290374197270665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12915607044024428618841596409598091698419935696871403869254098058074839454133 + (7488013703096395652000462823248217075106375129709911752405241957258337775 : Int) * 5) * (64578035220122143094207982047990458492099678484357019346270490290374197270665 : Int) = (12953047112539910597101598723714332783795467572519953428016124267861131143008 : Int) * 5 * 12915607044024428618841596409598091698419935696871403869254098058074839454133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082P00LogY ^ 2) * q11EdgeS003G020082P00LogH3)) = N3.frac (12953047112539910597101598723714332783795467572519953428016124267861131143008) (64578035220122143094207982047990458492099678484357019346270490290374197270665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64578035220122143094207982047990458492099678484357019346270490290374197270665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64578035220122143094207982047990458492099678484357019346270490290374197270665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12953047112539910597101598723714332783795467572519953428016124267861131143008 : Int) * 64578035220122143094207982047990458492099678484357019346270490290374197270665 = (12953047112539910597101598723714332783795467572519953428016124267861131143008 : Int) * 64578035220122143094207982047990458492099678484357019346270490290374197270665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082P00LogY ^ 2) * q11EdgeS003G020082P00LogH3)) = q11EdgeS003G020082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P00LogY ^ 2) 2 3 q11EdgeS003G020082P00LogH3 q11EdgeS003G020082P00LogH2 q11EdgeS003G020082P00LogH3_exact hBridge32
theorem q11EdgeS003G020082P00LogH1_exact : hsum (q11EdgeS003G020082P00LogY ^ 2) 1 5 = q11EdgeS003G020082P00LogH1 := by
  have hBridge1 : q11EdgeS003G020082P00LogY = N3.frac (149369235195) (2348392490747) := rfl
  have hInt2 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (149369235195 : Int) * (149369235195 : Int) * (5514947290596898480618009 : Int) = (22311168422739226688025 : Int) * 2348392490747 * 2348392490747 := rfl
  have hBridge6 : (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) = N3.frac (22311168422739226688025) (5514947290596898480618009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P00LogY ^ 2) = (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) := pow_two q11EdgeS003G020082P00LogY
  have hBridge8 : (q11EdgeS003G020082P00LogY ^ 2) = N3.frac (22311168422739226688025) (5514947290596898480618009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P00LogH1 = N3.frac (71402290643286071909103695590548212608822904576218427307909912700014438209282292133330102065934928717) (213686676221570218578349022932536801496010268463865985956542470515657363289676640798276372622147843591) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P00LogH2 = N3.frac (12953047112539910597101598723714332783795467572519953428016124267861131143008) (64578035220122143094207982047990458492099678484357019346270490290374197270665) := rfl
  have hInt19 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64578035220122143094207982047990458492099678484357019346270490290374197270665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71228892073856739526116340977512267165336756154621995318847490171885787763225546932758790874049281197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22311168422739226688025 : Int) * (12953047112539910597101598723714332783795467572519953428016124267861131143008 : Int) * (71228892073856739526116340977512267165336756154621995318847490171885787763225546932758790874049281197 : Int) = (57799523143110794329118204345315147828716140532143996354140842709550148685581733523770397295215840 : Int) * 5514947290596898480618009 * 64578035220122143094207982047990458492099678484357019346270490290374197270665 := rfl
  have hBridge23 : ((q11EdgeS003G020082P00LogY ^ 2) * q11EdgeS003G020082P00LogH2) = N3.frac (57799523143110794329118204345315147828716140532143996354140842709550148685581733523770397295215840) (71228892073856739526116340977512267165336756154621995318847490171885787763225546932758790874049281197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71228892073856739526116340977512267165336756154621995318847490171885787763225546932758790874049281197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (213686676221570218578349022932536801496010268463865985956542470515657363289676640798276372622147843591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71228892073856739526116340977512267165336756154621995318847490171885787763225546932758790874049281197 + (57799523143110794329118204345315147828716140532143996354140842709550148685581733523770397295215840 : Int) * 3) * (213686676221570218578349022932536801496010268463865985956542470515657363289676640798276372622147843591 : Int) = (71402290643286071909103695590548212608822904576218427307909912700014438209282292133330102065934928717 : Int) * 3 * 71228892073856739526116340977512267165336756154621995318847490171885787763225546932758790874049281197 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082P00LogY ^ 2) * q11EdgeS003G020082P00LogH2)) = N3.frac (71402290643286071909103695590548212608822904576218427307909912700014438209282292133330102065934928717) (213686676221570218578349022932536801496010268463865985956542470515657363289676640798276372622147843591) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (213686676221570218578349022932536801496010268463865985956542470515657363289676640798276372622147843591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (213686676221570218578349022932536801496010268463865985956542470515657363289676640798276372622147843591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71402290643286071909103695590548212608822904576218427307909912700014438209282292133330102065934928717 : Int) * 213686676221570218578349022932536801496010268463865985956542470515657363289676640798276372622147843591 = (71402290643286071909103695590548212608822904576218427307909912700014438209282292133330102065934928717 : Int) * 213686676221570218578349022932536801496010268463865985956542470515657363289676640798276372622147843591 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082P00LogY ^ 2) * q11EdgeS003G020082P00LogH2)) = q11EdgeS003G020082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P00LogY ^ 2) 1 4 q11EdgeS003G020082P00LogH2 q11EdgeS003G020082P00LogH1 q11EdgeS003G020082P00LogH2_exact hBridge32
theorem q11EdgeS003G020082P00LogH0_exact : hsum (q11EdgeS003G020082P00LogY ^ 2) 0 6 = q11EdgeS003G020082P00LogH0 := by
  have hBridge1 : q11EdgeS003G020082P00LogY = N3.frac (149369235195) (2348392490747) := rfl
  have hInt2 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (149369235195 : Int) * (149369235195 : Int) * (5514947290596898480618009 : Int) = (22311168422739226688025 : Int) * 2348392490747 * 2348392490747 := rfl
  have hBridge6 : (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) = N3.frac (22311168422739226688025) (5514947290596898480618009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P00LogY ^ 2) = (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) := pow_two q11EdgeS003G020082P00LogY
  have hBridge8 : (q11EdgeS003G020082P00LogY ^ 2) = N3.frac (22311168422739226688025) (5514947290596898480618009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P00LogH0 = N3.frac (393354608199039033870353914300221895594519079042128907069534562721242506139524845006046819408124298333088916998230413574114748) (392823585354935122952780430821214122715664345515838191213477769161492126354735075718694798625610456177568321110862202783276773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P00LogH1 = N3.frac (71402290643286071909103695590548212608822904576218427307909912700014438209282292133330102065934928717) (213686676221570218578349022932536801496010268463865985956542470515657363289676640798276372622147843591) := rfl
  have hInt19 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (213686676221570218578349022932536801496010268463865985956542470515657363289676640798276372622147843591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (392823585354935122952780430821214122715664345515838191213477769161492126354735075718694798625610456177568321110862202783276773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22311168422739226688025 : Int) * (71402290643286071909103695590548212608822904576218427307909912700014438209282292133330102065934928717 : Int) * (392823585354935122952780430821214122715664345515838191213477769161492126354735075718694798625610456177568321110862202783276773 : Int) = (531022844103910917573483479007772878854733526290715856056793559750379784789769287352020782513842155520595887368210790837975 : Int) * 5514947290596898480618009 * 213686676221570218578349022932536801496010268463865985956542470515657363289676640798276372622147843591 := rfl
  have hBridge23 : ((q11EdgeS003G020082P00LogY ^ 2) * q11EdgeS003G020082P00LogH1) = N3.frac (531022844103910917573483479007772878854733526290715856056793559750379784789769287352020782513842155520595887368210790837975) (392823585354935122952780430821214122715664345515838191213477769161492126354735075718694798625610456177568321110862202783276773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (392823585354935122952780430821214122715664345515838191213477769161492126354735075718694798625610456177568321110862202783276773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (392823585354935122952780430821214122715664345515838191213477769161492126354735075718694798625610456177568321110862202783276773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 392823585354935122952780430821214122715664345515838191213477769161492126354735075718694798625610456177568321110862202783276773 + (531022844103910917573483479007772878854733526290715856056793559750379784789769287352020782513842155520595887368210790837975 : Int) * 1) * (392823585354935122952780430821214122715664345515838191213477769161492126354735075718694798625610456177568321110862202783276773 : Int) = (393354608199039033870353914300221895594519079042128907069534562721242506139524845006046819408124298333088916998230413574114748 : Int) * 1 * 392823585354935122952780430821214122715664345515838191213477769161492126354735075718694798625610456177568321110862202783276773 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082P00LogY ^ 2) * q11EdgeS003G020082P00LogH1)) = N3.frac (393354608199039033870353914300221895594519079042128907069534562721242506139524845006046819408124298333088916998230413574114748) (392823585354935122952780430821214122715664345515838191213477769161492126354735075718694798625610456177568321110862202783276773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (392823585354935122952780430821214122715664345515838191213477769161492126354735075718694798625610456177568321110862202783276773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (392823585354935122952780430821214122715664345515838191213477769161492126354735075718694798625610456177568321110862202783276773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (393354608199039033870353914300221895594519079042128907069534562721242506139524845006046819408124298333088916998230413574114748 : Int) * 392823585354935122952780430821214122715664345515838191213477769161492126354735075718694798625610456177568321110862202783276773 = (393354608199039033870353914300221895594519079042128907069534562721242506139524845006046819408124298333088916998230413574114748 : Int) * 392823585354935122952780430821214122715664345515838191213477769161492126354735075718694798625610456177568321110862202783276773 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082P00LogY ^ 2) * q11EdgeS003G020082P00LogH1)) = q11EdgeS003G020082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P00LogY ^ 2) 0 5 q11EdgeS003G020082P00LogH1 q11EdgeS003G020082P00LogH0 q11EdgeS003G020082P00LogH1_exact hBridge32
theorem q11EdgeS003G020082P00LogP0_exact : (q11EdgeS003G020082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G020082P00LogP0 := by
  have hBridge1 : q11EdgeS003G020082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G020082P00LogP1_exact : (q11EdgeS003G020082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G020082P00LogP1 := by
  have hBridge1 : q11EdgeS003G020082P00LogP1 = N3.frac (22311168422739226688025) (5514947290596898480618009) := rfl
  have hBridge2 : q11EdgeS003G020082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082P00LogY = N3.frac (149369235195) (2348392490747) := rfl
  have hInt4 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (149369235195 : Int) * (149369235195 : Int) * (5514947290596898480618009 : Int) = (22311168422739226688025 : Int) * 2348392490747 * 2348392490747 := rfl
  have hBridge8 : (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) = N3.frac (22311168422739226688025) (5514947290596898480618009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P00LogY ^ 2) = (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) := pow_two q11EdgeS003G020082P00LogY
  have hBridge10 : (q11EdgeS003G020082P00LogY ^ 2) = N3.frac (22311168422739226688025) (5514947290596898480618009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (22311168422739226688025 : Int) * (5514947290596898480618009 : Int) = (22311168422739226688025 : Int) * 1 * 5514947290596898480618009 := rfl
  have hBridge15 : (q11EdgeS003G020082P00LogP0 * (q11EdgeS003G020082P00LogY ^ 2)) = N3.frac (22311168422739226688025) (5514947290596898480618009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22311168422739226688025 : Int) * 5514947290596898480618009 = (22311168422739226688025 : Int) * 5514947290596898480618009 := rfl
  have hBridge19 : (q11EdgeS003G020082P00LogP0 * (q11EdgeS003G020082P00LogY ^ 2)) = q11EdgeS003G020082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P00LogY ^ 2) 0 q11EdgeS003G020082P00LogP0 q11EdgeS003G020082P00LogP1 q11EdgeS003G020082P00LogP0_exact hBridge19
theorem q11EdgeS003G020082P00LogP2_exact : (q11EdgeS003G020082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G020082P00LogP2 := by
  have hBridge1 : q11EdgeS003G020082P00LogP2 = N3.frac (497788236387835992361672507189388410678400625) (30414643618062071416535100315655307665834575124081) := rfl
  have hBridge2 : q11EdgeS003G020082P00LogP1 = N3.frac (22311168422739226688025) (5514947290596898480618009) := rfl
  have hBridge3 : q11EdgeS003G020082P00LogY = N3.frac (149369235195) (2348392490747) := rfl
  have hInt4 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (149369235195 : Int) * (149369235195 : Int) * (5514947290596898480618009 : Int) = (22311168422739226688025 : Int) * 2348392490747 * 2348392490747 := rfl
  have hBridge8 : (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) = N3.frac (22311168422739226688025) (5514947290596898480618009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P00LogY ^ 2) = (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) := pow_two q11EdgeS003G020082P00LogY
  have hBridge10 : (q11EdgeS003G020082P00LogY ^ 2) = N3.frac (22311168422739226688025) (5514947290596898480618009) := hBridge9.trans hBridge8
  have hInt11 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30414643618062071416535100315655307665834575124081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22311168422739226688025 : Int) * (22311168422739226688025 : Int) * (30414643618062071416535100315655307665834575124081 : Int) = (497788236387835992361672507189388410678400625 : Int) * 5514947290596898480618009 * 5514947290596898480618009 := rfl
  have hBridge15 : (q11EdgeS003G020082P00LogP1 * (q11EdgeS003G020082P00LogY ^ 2)) = N3.frac (497788236387835992361672507189388410678400625) (30414643618062071416535100315655307665834575124081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30414643618062071416535100315655307665834575124081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30414643618062071416535100315655307665834575124081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (497788236387835992361672507189388410678400625 : Int) * 30414643618062071416535100315655307665834575124081 = (497788236387835992361672507189388410678400625 : Int) * 30414643618062071416535100315655307665834575124081 := rfl
  have hBridge19 : (q11EdgeS003G020082P00LogP1 * (q11EdgeS003G020082P00LogY ^ 2)) = q11EdgeS003G020082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P00LogY ^ 2) 1 q11EdgeS003G020082P00LogP1 q11EdgeS003G020082P00LogP2 q11EdgeS003G020082P00LogP1_exact hBridge19
theorem q11EdgeS003G020082P00LogP3_exact : (q11EdgeS003G020082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G020082P00LogP3 := by
  have hBridge1 : q11EdgeS003G020082P00LogP3 = N3.frac (11106237180907336087017566635539859047260009218216176387422840015625) (167735156415901670374566187137637554524934229829498751548754520234738174729) := rfl
  have hBridge2 : q11EdgeS003G020082P00LogP2 = N3.frac (497788236387835992361672507189388410678400625) (30414643618062071416535100315655307665834575124081) := rfl
  have hBridge3 : q11EdgeS003G020082P00LogY = N3.frac (149369235195) (2348392490747) := rfl
  have hInt4 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (149369235195 : Int) * (149369235195 : Int) * (5514947290596898480618009 : Int) = (22311168422739226688025 : Int) * 2348392490747 * 2348392490747 := rfl
  have hBridge8 : (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) = N3.frac (22311168422739226688025) (5514947290596898480618009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P00LogY ^ 2) = (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) := pow_two q11EdgeS003G020082P00LogY
  have hBridge10 : (q11EdgeS003G020082P00LogY ^ 2) = N3.frac (22311168422739226688025) (5514947290596898480618009) := hBridge9.trans hBridge8
  have hInt11 : (30414643618062071416535100315655307665834575124081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (167735156415901670374566187137637554524934229829498751548754520234738174729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (497788236387835992361672507189388410678400625 : Int) * (22311168422739226688025 : Int) * (167735156415901670374566187137637554524934229829498751548754520234738174729 : Int) = (11106237180907336087017566635539859047260009218216176387422840015625 : Int) * 30414643618062071416535100315655307665834575124081 * 5514947290596898480618009 := rfl
  have hBridge15 : (q11EdgeS003G020082P00LogP2 * (q11EdgeS003G020082P00LogY ^ 2)) = N3.frac (11106237180907336087017566635539859047260009218216176387422840015625) (167735156415901670374566187137637554524934229829498751548754520234738174729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (167735156415901670374566187137637554524934229829498751548754520234738174729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (167735156415901670374566187137637554524934229829498751548754520234738174729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11106237180907336087017566635539859047260009218216176387422840015625 : Int) * 167735156415901670374566187137637554524934229829498751548754520234738174729 = (11106237180907336087017566635539859047260009218216176387422840015625 : Int) * 167735156415901670374566187137637554524934229829498751548754520234738174729 := rfl
  have hBridge19 : (q11EdgeS003G020082P00LogP2 * (q11EdgeS003G020082P00LogY ^ 2)) = q11EdgeS003G020082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P00LogY ^ 2) 2 q11EdgeS003G020082P00LogP2 q11EdgeS003G020082P00LogP3 q11EdgeS003G020082P00LogP2_exact hBridge19
theorem q11EdgeS003G020082P00LogP4_exact : (q11EdgeS003G020082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G020082P00LogP4 := by
  have hBridge1 : q11EdgeS003G020082P00LogP4 = N3.frac (247793128286112085140469619698169245081543395554275010350063419687524281883739908000390625) (925050546413723889949562869837821651497879950060025913231785586647867373548383726399464816546094561) := rfl
  have hBridge2 : q11EdgeS003G020082P00LogP3 = N3.frac (11106237180907336087017566635539859047260009218216176387422840015625) (167735156415901670374566187137637554524934229829498751548754520234738174729) := rfl
  have hBridge3 : q11EdgeS003G020082P00LogY = N3.frac (149369235195) (2348392490747) := rfl
  have hInt4 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (149369235195 : Int) * (149369235195 : Int) * (5514947290596898480618009 : Int) = (22311168422739226688025 : Int) * 2348392490747 * 2348392490747 := rfl
  have hBridge8 : (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) = N3.frac (22311168422739226688025) (5514947290596898480618009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P00LogY ^ 2) = (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) := pow_two q11EdgeS003G020082P00LogY
  have hBridge10 : (q11EdgeS003G020082P00LogY ^ 2) = N3.frac (22311168422739226688025) (5514947290596898480618009) := hBridge9.trans hBridge8
  have hInt11 : (167735156415901670374566187137637554524934229829498751548754520234738174729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (925050546413723889949562869837821651497879950060025913231785586647867373548383726399464816546094561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11106237180907336087017566635539859047260009218216176387422840015625 : Int) * (22311168422739226688025 : Int) * (925050546413723889949562869837821651497879950060025913231785586647867373548383726399464816546094561 : Int) = (247793128286112085140469619698169245081543395554275010350063419687524281883739908000390625 : Int) * 167735156415901670374566187137637554524934229829498751548754520234738174729 * 5514947290596898480618009 := rfl
  have hBridge15 : (q11EdgeS003G020082P00LogP3 * (q11EdgeS003G020082P00LogY ^ 2)) = N3.frac (247793128286112085140469619698169245081543395554275010350063419687524281883739908000390625) (925050546413723889949562869837821651497879950060025913231785586647867373548383726399464816546094561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (925050546413723889949562869837821651497879950060025913231785586647867373548383726399464816546094561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (925050546413723889949562869837821651497879950060025913231785586647867373548383726399464816546094561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (247793128286112085140469619698169245081543395554275010350063419687524281883739908000390625 : Int) * 925050546413723889949562869837821651497879950060025913231785586647867373548383726399464816546094561 = (247793128286112085140469619698169245081543395554275010350063419687524281883739908000390625 : Int) * 925050546413723889949562869837821651497879950060025913231785586647867373548383726399464816546094561 := rfl
  have hBridge19 : (q11EdgeS003G020082P00LogP3 * (q11EdgeS003G020082P00LogY ^ 2)) = q11EdgeS003G020082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P00LogY ^ 2) 3 q11EdgeS003G020082P00LogP3 q11EdgeS003G020082P00LogP4 q11EdgeS003G020082P00LogP3_exact hBridge19
theorem q11EdgeS003G020082P00LogP5_exact : (q11EdgeS003G020082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G020082P00LogP5 := by
  have hBridge1 : q11EdgeS003G020082P00LogP5 = N3.frac (5528554219188874228676917794562459005937518773110739643376957360060724842907038665948184036456490712125009765625) (5101605004609547051334810789885897697606030461244651833941269729370027614996559424918114267865070859448939235206002633549049) := rfl
  have hBridge2 : q11EdgeS003G020082P00LogP4 = N3.frac (247793128286112085140469619698169245081543395554275010350063419687524281883739908000390625) (925050546413723889949562869837821651497879950060025913231785586647867373548383726399464816546094561) := rfl
  have hBridge3 : q11EdgeS003G020082P00LogY = N3.frac (149369235195) (2348392490747) := rfl
  have hInt4 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (149369235195 : Int) * (149369235195 : Int) * (5514947290596898480618009 : Int) = (22311168422739226688025 : Int) * 2348392490747 * 2348392490747 := rfl
  have hBridge8 : (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) = N3.frac (22311168422739226688025) (5514947290596898480618009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P00LogY ^ 2) = (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) := pow_two q11EdgeS003G020082P00LogY
  have hBridge10 : (q11EdgeS003G020082P00LogY ^ 2) = N3.frac (22311168422739226688025) (5514947290596898480618009) := hBridge9.trans hBridge8
  have hInt11 : (925050546413723889949562869837821651497879950060025913231785586647867373548383726399464816546094561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5101605004609547051334810789885897697606030461244651833941269729370027614996559424918114267865070859448939235206002633549049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (247793128286112085140469619698169245081543395554275010350063419687524281883739908000390625 : Int) * (22311168422739226688025 : Int) * (5101605004609547051334810789885897697606030461244651833941269729370027614996559424918114267865070859448939235206002633549049 : Int) = (5528554219188874228676917794562459005937518773110739643376957360060724842907038665948184036456490712125009765625 : Int) * 925050546413723889949562869837821651497879950060025913231785586647867373548383726399464816546094561 * 5514947290596898480618009 := rfl
  have hBridge15 : (q11EdgeS003G020082P00LogP4 * (q11EdgeS003G020082P00LogY ^ 2)) = N3.frac (5528554219188874228676917794562459005937518773110739643376957360060724842907038665948184036456490712125009765625) (5101605004609547051334810789885897697606030461244651833941269729370027614996559424918114267865070859448939235206002633549049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5101605004609547051334810789885897697606030461244651833941269729370027614996559424918114267865070859448939235206002633549049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5101605004609547051334810789885897697606030461244651833941269729370027614996559424918114267865070859448939235206002633549049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5528554219188874228676917794562459005937518773110739643376957360060724842907038665948184036456490712125009765625 : Int) * 5101605004609547051334810789885897697606030461244651833941269729370027614996559424918114267865070859448939235206002633549049 = (5528554219188874228676917794562459005937518773110739643376957360060724842907038665948184036456490712125009765625 : Int) * 5101605004609547051334810789885897697606030461244651833941269729370027614996559424918114267865070859448939235206002633549049 := rfl
  have hBridge19 : (q11EdgeS003G020082P00LogP4 * (q11EdgeS003G020082P00LogY ^ 2)) = q11EdgeS003G020082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P00LogY ^ 2) 4 q11EdgeS003G020082P00LogP4 q11EdgeS003G020082P00LogP5 q11EdgeS003G020082P00LogP4_exact hBridge19
theorem q11EdgeS003G020082P00LogP6_exact : (q11EdgeS003G020082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G020082P00LogP6 := by
  have hBridge1 : q11EdgeS003G020082P00LogP6 = N3.frac (123348504318568531969603686536324933098982273280619542853108425987358945933377768803739138968422042784832717885392465772563750244140625) (28135082697866999294851075084067963011848483970481775629938372380280369548523629764903825675752511846565090850240406859508195811279060835102534223441) := rfl
  have hBridge2 : q11EdgeS003G020082P00LogP5 = N3.frac (5528554219188874228676917794562459005937518773110739643376957360060724842907038665948184036456490712125009765625) (5101605004609547051334810789885897697606030461244651833941269729370027614996559424918114267865070859448939235206002633549049) := rfl
  have hBridge3 : q11EdgeS003G020082P00LogY = N3.frac (149369235195) (2348392490747) := rfl
  have hInt4 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (149369235195 : Int) * (149369235195 : Int) * (5514947290596898480618009 : Int) = (22311168422739226688025 : Int) * 2348392490747 * 2348392490747 := rfl
  have hBridge8 : (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) = N3.frac (22311168422739226688025) (5514947290596898480618009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P00LogY ^ 2) = (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) := pow_two q11EdgeS003G020082P00LogY
  have hBridge10 : (q11EdgeS003G020082P00LogY ^ 2) = N3.frac (22311168422739226688025) (5514947290596898480618009) := hBridge9.trans hBridge8
  have hInt11 : (5101605004609547051334810789885897697606030461244651833941269729370027614996559424918114267865070859448939235206002633549049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28135082697866999294851075084067963011848483970481775629938372380280369548523629764903825675752511846565090850240406859508195811279060835102534223441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5528554219188874228676917794562459005937518773110739643376957360060724842907038665948184036456490712125009765625 : Int) * (22311168422739226688025 : Int) * (28135082697866999294851075084067963011848483970481775629938372380280369548523629764903825675752511846565090850240406859508195811279060835102534223441 : Int) = (123348504318568531969603686536324933098982273280619542853108425987358945933377768803739138968422042784832717885392465772563750244140625 : Int) * 5101605004609547051334810789885897697606030461244651833941269729370027614996559424918114267865070859448939235206002633549049 * 5514947290596898480618009 := rfl
  have hBridge15 : (q11EdgeS003G020082P00LogP5 * (q11EdgeS003G020082P00LogY ^ 2)) = N3.frac (123348504318568531969603686536324933098982273280619542853108425987358945933377768803739138968422042784832717885392465772563750244140625) (28135082697866999294851075084067963011848483970481775629938372380280369548523629764903825675752511846565090850240406859508195811279060835102534223441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28135082697866999294851075084067963011848483970481775629938372380280369548523629764903825675752511846565090850240406859508195811279060835102534223441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28135082697866999294851075084067963011848483970481775629938372380280369548523629764903825675752511846565090850240406859508195811279060835102534223441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123348504318568531969603686536324933098982273280619542853108425987358945933377768803739138968422042784832717885392465772563750244140625 : Int) * 28135082697866999294851075084067963011848483970481775629938372380280369548523629764903825675752511846565090850240406859508195811279060835102534223441 = (123348504318568531969603686536324933098982273280619542853108425987358945933377768803739138968422042784832717885392465772563750244140625 : Int) * 28135082697866999294851075084067963011848483970481775629938372380280369548523629764903825675752511846565090850240406859508195811279060835102534223441 := rfl
  have hBridge19 : (q11EdgeS003G020082P00LogP5 * (q11EdgeS003G020082P00LogY ^ 2)) = q11EdgeS003G020082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P00LogY ^ 2) 5 q11EdgeS003G020082P00LogP5 q11EdgeS003G020082P00LogP6 q11EdgeS003G020082P00LogP5_exact hBridge19
def q11EdgeS003G020082P00LogPositive : QI := ⟨((832152233741 : Rat) / 549755813888), ((416076116871 : Rat) / 274877906944)⟩
theorem q11EdgeS003G020082P00LogPositive_exact : logPos q11EdgeS003G020082P00LogArgument q11EdgeS003G020082P00LogK = q11EdgeS003G020082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G020082P00LogArgument q11EdgeS003G020082P00LogK q11EdgeS003G020082P00LogDown q11EdgeS003G020082P00LogUp q11EdgeS003G020082P00LogY q11EdgeS003G020082P00LogH0 q11EdgeS003G020082P00LogP6 q11EdgeS003G020082P00LogPositive
    q11EdgeS003G020082P00LogDown_exact q11EdgeS003G020082P00LogUp_exact q11EdgeS003G020082P00LogY_exact q11EdgeS003G020082P00LogH0_exact q11EdgeS003G020082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P00LogDown = N3.frac (1248880862971) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G020082P00LogUp = N3.frac (312220215743) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G020082P00LogY = N3.frac (149369235195) (2348392490747) := rfl
  have hBridge7 : q11EdgeS003G020082P00LogH0 = N3.frac (393354608199039033870353914300221895594519079042128907069534562721242506139524845006046819408124298333088916998230413574114748) (392823585354935122952780430821214122715664345515838191213477769161492126354735075718694798625610456177568321110862202783276773) := rfl
  have hBridge8 : q11EdgeS003G020082P00LogP6 = N3.frac (123348504318568531969603686536324933098982273280619542853108425987358945933377768803739138968422042784832717885392465772563750244140625) (28135082697866999294851075084067963011848483970481775629938372380280369548523629764903825675752511846565090850240406859508195811279060835102534223441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1248880862971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1248880862970 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G020082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2348392490747 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2348392490746 rfl
  have hInt15 : (0 : Int) * 2348392490747 ≤ (149369235195 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149369235195 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G020082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (392823585354935122952780430821214122715664345515838191213477769161492126354735075718694798625610456177568321110862202783276773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (922503958035842845439672725205230760290851504038760850401246308717269600289225546144351319256310931526206562523300790310918336783742519431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (149369235195 : Int) * (393354608199039033870353914300221895594519079042128907069534562721242506139524845006046819408124298333088916998230413574114748 : Int) * (922503958035842845439672725205230760290851504038760850401246308717269600289225546144351319256310931526206562523300790310918336783742519431 : Int) = (58755076987119336823166464962998718163746454670358548033577606318290751122185918059254128565353809011509504893956512043954066357930155860 : Int) * 2348392490747 * 392823585354935122952780430821214122715664345515838191213477769161492126354735075718694798625610456177568321110862202783276773 := rfl
  have hBridge21 : (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogH0) = N3.frac (58755076987119336823166464962998718163746454670358548033577606318290751122185918059254128565353809011509504893956512043954066357930155860) (922503958035842845439672725205230760290851504038760850401246308717269600289225546144351319256310931526206562523300790310918336783742519431) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (922503958035842845439672725205230760290851504038760850401246308717269600289225546144351319256310931526206562523300790310918336783742519431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (922503958035842845439672725205230760290851504038760850401246308717269600289225546144351319256310931526206562523300790310918336783742519431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (58755076987119336823166464962998718163746454670358548033577606318290751122185918059254128565353809011509504893956512043954066357930155860 : Int) * (922503958035842845439672725205230760290851504038760850401246308717269600289225546144351319256310931526206562523300790310918336783742519431 : Int) = (117510153974238673646332929925997436327492909340717096067155212636581502244371836118508257130707618023019009787913024087908132715860311720 : Int) * 1 * 922503958035842845439672725205230760290851504038760850401246308717269600289225546144351319256310931526206562523300790310918336783742519431 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogH0)) = N3.frac (117510153974238673646332929925997436327492909340717096067155212636581502244371836118508257130707618023019009787913024087908132715860311720) (922503958035842845439672725205230760290851504038760850401246308717269600289225546144351319256310931526206562523300790310918336783742519431) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (28135082697866999294851075084067963011848483970481775629938372380280369548523629764903825675752511846565090850240406859508195811279060835102534223441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (66072216934216706938170208869105076074421529144015601097162179256237808110247018780187761223589531698896617998256409028543116060709826030433378194118419423000427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (149369235195 : Int) * (123348504318568531969603686536324933098982273280619542853108425987358945933377768803739138968422042784832717885392465772563750244140625 : Int) * (66072216934216706938170208869105076074421529144015601097162179256237808110247018780187761223589531698896617998256409028543116060709826030433378194118419423000427 : Int) = (18424471752511736257493609645183373843004523392788624731739333818142068492009992749230045244001021786750031016554270274863062188348279686279296875 : Int) * 2348392490747 * 28135082697866999294851075084067963011848483970481775629938372380280369548523629764903825675752511846565090850240406859508195811279060835102534223441 := rfl
  have hBridge31 : (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogP6) = N3.frac (18424471752511736257493609645183373843004523392788624731739333818142068492009992749230045244001021786750031016554270274863062188348279686279296875) (66072216934216706938170208869105076074421529144015601097162179256237808110247018780187761223589531698896617998256409028543116060709826030433378194118419423000427) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2348392490747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (149369235195 : Int) * (149369235195 : Int) * (5514947290596898480618009 : Int) = (22311168422739226688025 : Int) * 2348392490747 * 2348392490747 := rfl
  have hBridge36 : (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) = N3.frac (22311168422739226688025) (5514947290596898480618009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G020082P00LogY ^ 2) = (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogY) := pow_two q11EdgeS003G020082P00LogY
  have hBridge38 : (q11EdgeS003G020082P00LogY ^ 2) = N3.frac (22311168422739226688025) (5514947290596898480618009) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5514947290596898480618009 - (22311168422739226688025 : Int) * 1) * (5514947290596898480618009 : Int) = (5492636122174159253929984 : Int) * 1 * 5514947290596898480618009 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G020082P00LogY ^ 2)) = N3.frac (5492636122174159253929984) (5514947290596898480618009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (66072216934216706938170208869105076074421529144015601097162179256237808110247018780187761223589531698896617998256409028543116060709826030433378194118419423000427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5514947290596898480618009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (65804916399432534865664792732696148941281039711733309338817766064456458050076124559866795317220259548065750644240684905585989768663298727646306296440687639396352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5492636122174159253929984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (18424471752511736257493609645183373843004523392788624731739333818142068492009992749230045244001021786750031016554270274863062188348279686279296875 : Int) * 5514947290596898480618009 * (65804916399432534865664792732696148941281039711733309338817766064456458050076124559866795317220259548065750644240684905585989768663298727646306296440687639396352 : Int) = (18424471752511736257493609645183373843004523392788624731739333818142068492009992749230045244001021786750031016554270274863062188348279686279296875 : Int) * 66072216934216706938170208869105076074421529144015601097162179256237808110247018780187761223589531698896617998256409028543116060709826030433378194118419423000427 * (5492636122174159253929984 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogP6) / ((1 : Rat) - (q11EdgeS003G020082P00LogY ^ 2))) = N3.frac (18424471752511736257493609645183373843004523392788624731739333818142068492009992749230045244001021786750031016554270274863062188348279686279296875) (65804916399432534865664792732696148941281039711733309338817766064456458050076124559866795317220259548065750644240684905585989768663298727646306296440687639396352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (65804916399432534865664792732696148941281039711733309338817766064456458050076124559866795317220259548065750644240684905585989768663298727646306296440687639396352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (32902458199716267432832396366348074470640519855866654669408883032228229025038062279933397658610129774032875322120342452792994884331649363823153148220343819698176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (18424471752511736257493609645183373843004523392788624731739333818142068492009992749230045244001021786750031016554270274863062188348279686279296875 : Int) * (32902458199716267432832396366348074470640519855866654669408883032228229025038062279933397658610129774032875322120342452792994884331649363823153148220343819698176 : Int) = (18424471752511736257493609645183373843004523392788624731739333818142068492009992749230045244001021786750031016554270274863062188348279686279296875 : Int) * 1 * 65804916399432534865664792732696148941281039711733309338817766064456458050076124559866795317220259548065750644240684905585989768663298727646306296440687639396352 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogP6) / ((1 : Rat) - (q11EdgeS003G020082P00LogY ^ 2)))) = N3.frac (18424471752511736257493609645183373843004523392788624731739333818142068492009992749230045244001021786750031016554270274863062188348279686279296875) (32902458199716267432832396366348074470640519855866654669408883032228229025038062279933397658610129774032875322120342452792994884331649363823153148220343819698176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G020082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G020082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G020082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G020082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((312220215743 : Int) * 1099511627776 - (1248880862971 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G020082P00LogUp - q11EdgeS003G020082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1248880862971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1248880862971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1248880862971 : Int) = (1 : Int) * 1099511627776 * (1248880862971 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G020082P00LogUp - q11EdgeS003G020082P00LogDown) / q11EdgeS003G020082P00LogDown) = N3.frac (1) (1248880862971) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (922503958035842845439672725205230760290851504038760850401246308717269600289225546144351319256310931526206562523300790310918336783742519431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (32902458199716267432832396366348074470640519855866654669408883032228229025038062279933397658610129774032875322120342452792994884331649363823153148220343819698176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (361927040196878941761156360029828819177045718414533201363497713354510519275418685079267374244711427514361628543323766980722943727648143002054684630423782016679936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((117510153974238673646332929925997436327492909340717096067155212636581502244371836118508257130707618023019009787913024087908132715860311720 : Int) * 32902458199716267432832396366348074470640519855866654669408883032228229025038062279933397658610129774032875322120342452792994884331649363823153148220343819698176 - (18424471752511736257493609645183373843004523392788624731739333818142068492009992749230045244001021786750031016554270274863062188348279686279296875 : Int) * 922503958035842845439672725205230760290851504038760850401246308717269600289225546144351319256310931526206562523300790310918336783742519431) * (361927040196878941761156360029828819177045718414533201363497713354510519275418685079267374244711427514361628543323766980722943727648143002054684630423782016679936 : Int) = (46102894031510559978279912044412797112387254257080866630282967642555154821700949468467942182026647994563972115153556898836121094128969576261656731575521020206695 : Int) * 922503958035842845439672725205230760290851504038760850401246308717269600289225546144351319256310931526206562523300790310918336783742519431 * 32902458199716267432832396366348074470640519855866654669408883032228229025038062279933397658610129774032875322120342452792994884331649363823153148220343819698176 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogP6) / ((1 : Rat) - (q11EdgeS003G020082P00LogY ^ 2))))) = N3.frac (46102894031510559978279912044412797112387254257080866630282967642555154821700949468467942182026647994563972115153556898836121094128969576261656731575521020206695) (361927040196878941761156360029828819177045718414533201363497713354510519275418685079267374244711427514361628543323766980722943727648143002054684630423782016679936) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G020082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (361927040196878941761156360029828819177045718414533201363497713354510519275418685079267374244711427514361628543323766980722943727648143002054684630423782016679936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (172580261324347945099428348555483254993937358100191689187764031102423915517529814281114279863696779019528211852704890718804809440445014477755873027049914368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((46102894031510559978279912044412797112387254257080866630282967642555154821700949468467942182026647994563972115153556898836121094128969576261656731575521020206695 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 361927040196878941761156360029828819177045718414533201363497713354510519275418685079267374244711427514361628543323766980722943727648143002054684630423782016679936) * (172580261324347945099428348555483254993937358100191689187764031102423915517529814281114279863696779019528211852704890718804809440445014477755873027049914368000000000000000000000 : Int) = (261230616089466010839166732938851529483902680475504685362055708767421891708951897949687849305795031486286387765878815331465462727368736021204744371553727027928120626588522928787 : Int) * 361927040196878941761156360029828819177045718414533201363497713354510519275418685079267374244711427514361628543323766980722943727648143002054684630423782016679936 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogP6) / ((1 : Rat) - (q11EdgeS003G020082P00LogY ^ 2))))) + ((q11EdgeS003G020082P00LogK : Rat) * L2.lo)) = N3.frac (261230616089466010839166732938851529483902680475504685362055708767421891708951897949687849305795031486286387765878815331465462727368736021204744371553727027928120626588522928787) (172580261324347945099428348555483254993937358100191689187764031102423915517529814281114279863696779019528211852704890718804809440445014477755873027049914368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (922503958035842845439672725205230760290851504038760850401246308717269600289225546144351319256310931526206562523300790310918336783742519431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (32902458199716267432832396366348074470640519855866654669408883032228229025038062279933397658610129774032875322120342452792994884331649363823153148220343819698176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (51703862885268420251593765718546974168149388344933314480499673336358645610774097868466767749244489644908804077617680997246134818235449000293526375774826002382848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((117510153974238673646332929925997436327492909340717096067155212636581502244371836118508257130707618023019009787913024087908132715860311720 : Int) * 32902458199716267432832396366348074470640519855866654669408883032228229025038062279933397658610129774032875322120342452792994884331649363823153148220343819698176 + (18424471752511736257493609645183373843004523392788624731739333818142068492009992749230045244001021786750031016554270274863062188348279686279296875 : Int) * 922503958035842845439672725205230760290851504038760850401246308717269600289225546144351319256310931526206562523300790310918336783742519431) * (51703862885268420251593765718546974168149388344933314480499673336358645610774097868466767749244489644908804077617680997246134818235449000293526375774826002382848 : Int) = (6586127718787280759522638186087208853114206898757916104256801284614179012434992656282109485981018722222762876804695057074069326867859509089971484818374166391135 : Int) * 922503958035842845439672725205230760290851504038760850401246308717269600289225546144351319256310931526206562523300790310918336783742519431 * 32902458199716267432832396366348074470640519855866654669408883032228229025038062279933397658610129774032875322120342452792994884331649363823153148220343819698176 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogP6) / ((1 : Rat) - (q11EdgeS003G020082P00LogY ^ 2))))) = N3.frac (6586127718787280759522638186087208853114206898757916104256801284614179012434992656282109485981018722222762876804695057074069326867859509089971484818374166391135) (51703862885268420251593765718546974168149388344933314480499673336358645610774097868466767749244489644908804077617680997246134818235449000293526375774826002382848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (51703862885268420251593765718546974168149388344933314480499673336358645610774097868466767749244489644908804077617680997246134818235449000293526375774826002382848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1248880862971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (361927040196878941761156360029828819177045718414533201363497713354510519275418685079267374244711427514361628543323766980722943727648143002054684630423782016679936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6586127718787280759522638186087208853114206898757916104256801284614179012434992656282109485981018722222762876804695057074069326867859509089971484818374166391135 : Int) * 1248880862971 + (1 : Int) * 51703862885268420251593765718546974168149388344933314480499673336358645610774097868466767749244489644908804077617680997246134818235449000293526375774826002382848) * (361927040196878941761156360029828819177045718414533201363497713354510519275418685079267374244711427514361628543323766980722943727648143002054684630423782016679936 : Int) = (46102894031800766410524122263393747153656337781853155644199539215391440616084044741625122762048724861188802847942340329107744708041652297807657340595145484542361 : Int) * 51703862885268420251593765718546974168149388344933314480499673336358645610774097868466767749244489644908804077617680997246134818235449000293526375774826002382848 * 1248880862971 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogP6) / ((1 : Rat) - (q11EdgeS003G020082P00LogY ^ 2))))) + ((q11EdgeS003G020082P00LogUp - q11EdgeS003G020082P00LogDown) / q11EdgeS003G020082P00LogDown)) = N3.frac (46102894031800766410524122263393747153656337781853155644199539215391440616084044741625122762048724861188802847942340329107744708041652297807657340595145484542361) (361927040196878941761156360029828819177045718414533201363497713354510519275418685079267374244711427514361628543323766980722943727648143002054684630423782016679936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G020082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (361927040196878941761156360029828819177045718414533201363497713354510519275418685079267374244711427514361628543323766980722943727648143002054684630423782016679936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (172580261324347945099428348555483254993937358100191689187764031102423915517529814281114279863696779019528211852704890718804809440445014477755873027049914368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((46102894031800766410524122263393747153656337781853155644199539215391440616084044741625122762048724861188802847942340329107744708041652297807657340595145484542361 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 361927040196878941761156360029828819177045718414533201363497713354510519275418685079267374244711427514361628543323766980722943727648143002054684630423782016679936) * (172580261324347945099428348555483254993937358100191689187764031102423915517529814281114279863696779019528211852704890718804809440445014477755873027049914368000000000000000000000 : Int) = (261230616089604392049955490405823264448650775150965475353563555127468923205529204077172267039260662130504530027993438537270452957451882238316067964919835326391834925438032913773 : Int) * 361927040196878941761156360029828819177045718414533201363497713354510519275418685079267374244711427514361628543323766980722943727648143002054684630423782016679936 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogP6) / ((1 : Rat) - (q11EdgeS003G020082P00LogY ^ 2))))) + ((q11EdgeS003G020082P00LogUp - q11EdgeS003G020082P00LogDown) / q11EdgeS003G020082P00LogDown)) + ((q11EdgeS003G020082P00LogK : Rat) * L2.hi)) = N3.frac (261230616089604392049955490405823264448650775150965475353563555127468923205529204077172267039260662130504530027993438537270452957451882238316067964919835326391834925438032913773) (172580261324347945099428348555483254993937358100191689187764031102423915517529814281114279863696779019528211852704890718804809440445014477755873027049914368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (172580261324347945099428348555483254993937358100191689187764031102423915517529814281114279863696779019528211852704890718804809440445014477755873027049914368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1664304467482 : Int) * 172580261324347945099428348555483254993937358100191689187764031102423915517529814281114279863696779019528211852704890718804809440445014477755873027049914368000000000000000000000 ≤ (261230616089466010839166732938851529483902680475504685362055708767421891708951897949687849305795031486286387765878815331465462727368736021204744371553727027928120626588522928787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132802374812405083816278820980161487386301821784919358268118637023085752357663943167503309285388127380854467196653335613929234543205543858697441048873941488827911190093299187712 rfl
  have hInt114 : (261230616089466010839166732938851529483902680475504685362055708767421891708951897949687849305795031486286387765878815331465462727368736021204744371553727027928120626588522928787 : Int) * 1099511627776 < ((1664304467482 : Int)+1) * 172580261324347945099428348555483254993937358100191689187764031102423915517529814281114279863696779019528211852704890718804809440445014477755873027049914368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39777886511942861283149527575321767607635536315272330919645394079338163159865871113610970578308651638673744656051555104875574897239470619058431978175972879172088809906700812287 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogP6) / ((1 : Rat) - (q11EdgeS003G020082P00LogY ^ 2))))) + ((q11EdgeS003G020082P00LogK : Rat) * L2.lo))) = N3.frac (1664304467482) 1099511627776 := root129_rdn_cert (1664304467482 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (172580261324347945099428348555483254993937358100191689187764031102423915517529814281114279863696779019528211852704890718804809440445014477755873027049914368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1664304467484 : Int)-1) * 172580261324347945099428348555483254993937358100191689187764031102423915517529814281114279863696779019528211852704890718804809440445014477755873027049914368000000000000000000000 < (261230616089604392049955490405823264448650775150965475353563555127468923205529204077172267039260662130504530027993438537270452957451882238316067964919835326391834925438032913773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112373863816017634107417340897709786802816110110409037091782778639117069691585243084745088796368469809714472251496705197621286102248638124784818375964175919859158842015479758847 rfl
  have hInt118 : (261230616089604392049955490405823264448650775150965475353563555127468923205529204077172267039260662130504530027993438537270452957451882238316067964919835326391834925438032913773 : Int) * 1099511627776 ≤ (1664304467484 : Int) * 172580261324347945099428348555483254993937358100191689187764031102423915517529814281114279863696779019528211852704890718804809440445014477755873027049914368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60206397508330310992011007657773468191121247989782652095981252463306845825944571196369191067328309209813739601208185521183523338196376352971054651085738448140841157984520241152 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogP6) / ((1 : Rat) - (q11EdgeS003G020082P00LogY ^ 2))))) + ((q11EdgeS003G020082P00LogUp - q11EdgeS003G020082P00LogDown) / q11EdgeS003G020082P00LogDown)) + ((q11EdgeS003G020082P00LogK : Rat) * L2.hi))) = N3.frac (1664304467484) 1099511627776 := root129_rup_cert (1664304467484 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G020082P00LogPositive.lo = N3.frac (832152233741) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G020082P00LogPositive.hi = N3.frac (416076116871) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1664304467482 : Int) * 549755813888 = (832152233741 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogP6) / ((1 : Rat) - (q11EdgeS003G020082P00LogY ^ 2))))) + ((q11EdgeS003G020082P00LogK : Rat) * L2.lo))) = q11EdgeS003G020082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1664304467484 : Int) * 274877906944 = (416076116871 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082P00LogY * q11EdgeS003G020082P00LogP6) / ((1 : Rat) - (q11EdgeS003G020082P00LogY ^ 2))))) + ((q11EdgeS003G020082P00LogUp - q11EdgeS003G020082P00LogDown) / q11EdgeS003G020082P00LogDown)) + ((q11EdgeS003G020082P00LogK : Rat) * L2.hi))) = q11EdgeS003G020082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G020082P00LogValue : QI := ⟨((832152233741 : Rat) / 549755813888), ((416076116871 : Rat) / 274877906944)⟩
theorem q11EdgeS003G020082P00LogValue_exact : logI q11EdgeS003G020082P00LogArgument = q11EdgeS003G020082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G020082P00LogArgument q11EdgeS003G020082P00LogK q11EdgeS003G020082P00LogPositive q11EdgeS003G020082P00LogValue q11EdgeS003G020082P00LogK_exact q11EdgeS003G020082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P00LogArgument = N3.frac (7369555136101916481265040779534565755779361) (1622034535864611819557033574258384025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1622034535864611819557033574258384025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1622034535864611819557033574258384024999999 rfl
  have hInt7 : (0 : Int) * 1622034535864611819557033574258384025000000 < (7369555136101916481265040779534565755779361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7369555136101916481265040779534565755779360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G020082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082P00LogPositive.lo = N3.frac (832152233741) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G020082P00LogPositive.hi = N3.frac (416076116871) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G020082P00LogValue.lo = N3.frac (832152233741) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G020082P00LogValue.hi = N3.frac (416076116871) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (832152233741 : Int) * 549755813888 = (832152233741 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G020082P00LogPositive.lo = q11EdgeS003G020082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (416076116871 : Int) * 274877906944 = (416076116871 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G020082P00LogPositive.hi = q11EdgeS003G020082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G020082P00AtanMagnitude : Rat := ((2686058803150910145519 : Rat) / 393247049725000000000)
def q11EdgeS003G020082P00AtanReduced : Rat := ((393247049725000000000 : Rat) / 2686058803150910145519)
def q11EdgeS003G020082P00AtanRatio : Rat := ((-65474741426524126207 : Rat) / 655146015431096504828)
def q11EdgeS003G020082P00AtanDown : Rat := ((-109884266757 : Rat) / 1099511627776)
def q11EdgeS003G020082P00AtanUp : Rat := ((-27471066689 : Rat) / 274877906944)
def q11EdgeS003G020082P00AtanIndex : Nat := 1
theorem q11EdgeS003G020082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G020082P00AtanArgument = q11EdgeS003G020082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G020082P00AtanArgument = N3.frac (2686058803150910145519) (393247049725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (0 : Int) * 393247049725000000000 ≤ (2686058803150910145519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2686058803150910145519 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G020082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G020082P00AtanMagnitude = N3.frac (2686058803150910145519) (393247049725000000000) := rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2686058803150910145519 : Int) * 393247049725000000000 = (2686058803150910145519 : Int) * 393247049725000000000 := rfl
  have hBridge11 : q11EdgeS003G020082P00AtanArgument = q11EdgeS003G020082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G020082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G020082P00AtanMagnitude = q11EdgeS003G020082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G020082P00AtanMagnitude = N3.frac (2686058803150910145519) (393247049725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (1 : Int) * 393247049725000000000 < (2686058803150910145519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2292811753425910145518 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G020082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2686058803150910145519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2686058803150910145519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 393247049725000000000 * (2686058803150910145519 : Int) = (393247049725000000000 : Int) * 1 * (2686058803150910145519 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G020082P00AtanMagnitude) = N3.frac (393247049725000000000) (2686058803150910145519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G020082P00AtanReduced = N3.frac (393247049725000000000) (2686058803150910145519) := rfl
  have hInt14 : (2686058803150910145519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2686058803150910145519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (393247049725000000000 : Int) * 2686058803150910145519 = (393247049725000000000 : Int) * 2686058803150910145519 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G020082P00AtanMagnitude) = q11EdgeS003G020082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G020082P00AtanIndex_exact : atIdx q11EdgeS003G020082P00AtanReduced = q11EdgeS003G020082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G020082P00AtanReduced = N3.frac (393247049725000000000) (2686058803150910145519) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2686058803150910145519 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2686058803150910145518 rfl
  have hInt12 : (1 : Int) * 2686058803150910145519 ≤ (393247049725000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 459917594649089854481 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G020082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2686058803150910145519 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2686058803150910145518 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (393247049725000000000 : Int) * 8 < (3 : Int) * 2686058803150910145519 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4912200011652730436556 rfl
  have hBridge25 : q11EdgeS003G020082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G020082P00AtanIndex]
theorem q11EdgeS003G020082P00AtanRatio_exact : (q11EdgeS003G020082P00AtanReduced - (q11EdgeS003G020082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G020082P00AtanReduced * ((q11EdgeS003G020082P00AtanIndex : Rat) / 4)) = q11EdgeS003G020082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G020082P00AtanReduced = N3.frac (393247049725000000000) (2686058803150910145519) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G020082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G020082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G020082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G020082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2686058803150910145519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10744235212603640582076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((393247049725000000000 : Int) * 4 - (1 : Int) * 2686058803150910145519) * (10744235212603640582076 : Int) = (-1113070604250910145519 : Int) * 2686058803150910145519 * 4 := rfl
  have hBridge16 : (q11EdgeS003G020082P00AtanReduced - ((q11EdgeS003G020082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1113070604250910145519) (10744235212603640582076) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2686058803150910145519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2686058803150910145519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (393247049725000000000 : Int) * (1 : Int) * (2686058803150910145519 : Int) = (98311762431250000000 : Int) * 2686058803150910145519 * 4 := rfl
  have hBridge22 : (q11EdgeS003G020082P00AtanReduced * ((q11EdgeS003G020082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (98311762431250000000) (2686058803150910145519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2686058803150910145519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2686058803150910145519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2686058803150910145519 + (98311762431250000000 : Int) * 1) * (2686058803150910145519 : Int) = (2784370565582160145519 : Int) * 1 * 2686058803150910145519 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G020082P00AtanReduced * ((q11EdgeS003G020082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2784370565582160145519) (2686058803150910145519) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10744235212603640582076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2686058803150910145519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (655146015431096504828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2784370565582160145519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1113070604250910145519 : Int) * 2686058803150910145519 * (655146015431096504828 : Int) = (-65474741426524126207 : Int) * 10744235212603640582076 * (2784370565582160145519 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082P00AtanReduced - ((q11EdgeS003G020082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082P00AtanReduced * ((q11EdgeS003G020082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-65474741426524126207) (655146015431096504828) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G020082P00AtanRatio = N3.frac (-65474741426524126207) (655146015431096504828) := rfl
  have hInt35 : (655146015431096504828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (655146015431096504828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-65474741426524126207 : Int) * 655146015431096504828 = (-65474741426524126207 : Int) * 655146015431096504828 := rfl
  have hBridge38 : ((q11EdgeS003G020082P00AtanReduced - ((q11EdgeS003G020082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082P00AtanReduced * ((q11EdgeS003G020082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G020082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G020082P00AtanDown_exact : rdn q11EdgeS003G020082P00AtanRatio = q11EdgeS003G020082P00AtanDown := by
  have hBridge1 : q11EdgeS003G020082P00AtanRatio = N3.frac (-65474741426524126207) (655146015431096504828) := rfl
  have hInt2 : 0 < (655146015431096504828 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-109884266757 : Int) * 655146015431096504828 ≤ (-65474741426524126207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326004381935659677164 rfl
  have hInt4 : (-65474741426524126207 : Int) * 1099511627776 < ((-109884266757 : Int)+1) * 655146015431096504828 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 329141633495436827663 rfl
  have hBridge5 : (rdn q11EdgeS003G020082P00AtanRatio) = N3.frac (-109884266757) 1099511627776 := root129_rdn_cert (-109884266757 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082P00AtanDown = N3.frac (-109884266757) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-109884266757 : Int) * 1099511627776 = (-109884266757 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G020082P00AtanRatio) = q11EdgeS003G020082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G020082P00AtanUp_exact : rup q11EdgeS003G020082P00AtanRatio = q11EdgeS003G020082P00AtanUp := by
  have hBridge1 : q11EdgeS003G020082P00AtanRatio = N3.frac (-65474741426524126207) (655146015431096504828) := rfl
  have hInt2 : 0 < (655146015431096504828 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-109884266756 : Int)-1) * 655146015431096504828 < (-65474741426524126207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326004381935659677163 rfl
  have hInt4 : (-65474741426524126207 : Int) * 1099511627776 ≤ (-109884266756 : Int) * 655146015431096504828 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 329141633495436827664 rfl
  have hBridge5 : (rup q11EdgeS003G020082P00AtanRatio) = N3.frac (-109884266756) 1099511627776 := root129_rup_cert (-109884266756 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082P00AtanUp = N3.frac (-27471066689) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-109884266756 : Int) * 274877906944 = (-27471066689 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G020082P00AtanRatio) = q11EdgeS003G020082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G020082P00AtanH0 : Rat := ((990876041498907762222377061404983299512122736409723060376768038634627298443949918180705643549576652510212499826356380430837 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G020082P00AtanH1 : Rat := ((817461768160651466766719326549825978714031429046257615551080129999868193364036497286527689743614281 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G020082P00AtanH2 : Rat := ((135084118405538970302258161670259257160261881068436961226486061445932924357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G020082P00AtanH3 : Rat := ((15952651095590976902058440963886981704791487470871 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G020082P00AtanH4 : Rat := ((13189513047034409104094495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G020082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082P00AtanP1 : Rat := ((12074552080723535297049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G020082P00AtanP2 : Rat := ((145794807950105055652396344949915784668108401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G020082P00AtanP3 : Rat := ((1760407001692629225624539212111616399521159591247397811794467408649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G020082P00AtanP4 : Rat := ((21256126025208016339830385175199948810379255336679299109204456377799975512171603486776801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G020082P00AtanP5 : Rat := ((256658200725797143586532825928866929792272743984839480036358491088061327579826768049500082054163776855096960249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G020082P00AtanP6 : Rat := ((3099032811608432677253030096989875852610932972200695719823028055333701712266212540059768015607930568691376122370388598083457160005201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G020082P00AtanH6_exact : hsum (-q11EdgeS003G020082P00AtanDown ^ 2) 6 0 = q11EdgeS003G020082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G020082P00AtanDown = N3.frac (-109884266757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109884266757 : Int) * (-109884266757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12074552080723535297049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P00AtanDown ^ 2) = (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) := pow_two q11EdgeS003G020082P00AtanDown
  have hBridge8 : (q11EdgeS003G020082P00AtanDown ^ 2) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P00AtanDown ^ 2)) = N3.frac (-12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G020082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G020082P00AtanH5_exact : hsum (-q11EdgeS003G020082P00AtanDown ^ 2) 5 1 = q11EdgeS003G020082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G020082P00AtanDown = N3.frac (-109884266757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109884266757 : Int) * (-109884266757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12074552080723535297049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P00AtanDown ^ 2) = (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) := pow_two q11EdgeS003G020082P00AtanDown
  have hBridge8 : (q11EdgeS003G020082P00AtanDown ^ 2) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P00AtanDown ^ 2)) = N3.frac (-12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12074552080723535297049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P00AtanDown ^ 2)) * q11EdgeS003G020082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082P00AtanDown ^ 2)) * q11EdgeS003G020082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082P00AtanDown ^ 2)) * q11EdgeS003G020082P00AtanH6)) = q11EdgeS003G020082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P00AtanDown ^ 2) 5 0 q11EdgeS003G020082P00AtanH6 q11EdgeS003G020082P00AtanH5 q11EdgeS003G020082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b24af023bc1bd0d0 : q11EdgeS003G020082P00AtanH4 = N3.frac (13189513047034409104094495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G020082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P00AtanH4_exact : hsum (-q11EdgeS003G020082P00AtanDown ^ 2) 4 2 = q11EdgeS003G020082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G020082P00AtanDown = N3.frac (-109884266757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109884266757 : Int) * (-109884266757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12074552080723535297049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P00AtanDown ^ 2) = (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) := pow_two q11EdgeS003G020082P00AtanDown
  have hBridge8 : (q11EdgeS003G020082P00AtanDown ^ 2) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P00AtanDown ^ 2)) = N3.frac (-12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P00AtanH4 = N3.frac (13189513047034409104094495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b24af023bc1bd0d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12074552080723535297049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12074552080723535297049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P00AtanDown ^ 2)) * q11EdgeS003G020082P00AtanH5) = N3.frac (-12074552080723535297049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12074552080723535297049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13189513047034409104094495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082P00AtanDown ^ 2)) * q11EdgeS003G020082P00AtanH5)) = N3.frac (13189513047034409104094495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13189513047034409104094495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13189513047034409104094495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082P00AtanDown ^ 2)) * q11EdgeS003G020082P00AtanH5)) = q11EdgeS003G020082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P00AtanDown ^ 2) 4 1 q11EdgeS003G020082P00AtanH5 q11EdgeS003G020082P00AtanH4 q11EdgeS003G020082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1bc39f29049206f5 : q11EdgeS003G020082P00AtanH3 = N3.frac (15952651095590976902058440963886981704791487470871) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G020082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P00AtanH3_exact : hsum (-q11EdgeS003G020082P00AtanDown ^ 2) 3 3 = q11EdgeS003G020082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G020082P00AtanDown = N3.frac (-109884266757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109884266757 : Int) * (-109884266757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12074552080723535297049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P00AtanDown ^ 2) = (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) := pow_two q11EdgeS003G020082P00AtanDown
  have hBridge8 : (q11EdgeS003G020082P00AtanDown ^ 2) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P00AtanDown ^ 2)) = N3.frac (-12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P00AtanH3 = N3.frac (15952651095590976902058440963886981704791487470871) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1bc39f29049206f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P00AtanH4 = N3.frac (13189513047034409104094495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b24af023bc1bd0d0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12074552080723535297049 : Int) * (13189513047034409104094495 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-17695273578422171168870313713161644489110071695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P00AtanDown ^ 2)) * q11EdgeS003G020082P00AtanH4) = N3.frac (-17695273578422171168870313713161644489110071695) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-17695273578422171168870313713161644489110071695 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15952651095590976902058440963886981704791487470871 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082P00AtanDown ^ 2)) * q11EdgeS003G020082P00AtanH4)) = N3.frac (15952651095590976902058440963886981704791487470871) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15952651095590976902058440963886981704791487470871 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15952651095590976902058440963886981704791487470871 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082P00AtanDown ^ 2)) * q11EdgeS003G020082P00AtanH4)) = q11EdgeS003G020082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P00AtanDown ^ 2) 3 2 q11EdgeS003G020082P00AtanH4 q11EdgeS003G020082P00AtanH3 q11EdgeS003G020082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_58171cf5c8285ff5 : q11EdgeS003G020082P00AtanH2 = N3.frac (135084118405538970302258161670259257160261881068436961226486061445932924357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G020082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P00AtanH2_exact : hsum (-q11EdgeS003G020082P00AtanDown ^ 2) 2 4 = q11EdgeS003G020082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G020082P00AtanDown = N3.frac (-109884266757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109884266757 : Int) * (-109884266757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12074552080723535297049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P00AtanDown ^ 2) = (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) := pow_two q11EdgeS003G020082P00AtanDown
  have hBridge8 : (q11EdgeS003G020082P00AtanDown ^ 2) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P00AtanDown ^ 2)) = N3.frac (-12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P00AtanH2 = N3.frac (135084118405538970302258161670259257160261881068436961226486061445932924357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_58171cf5c8285ff5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P00AtanH3 = N3.frac (15952651095590976902058440963886981704791487470871) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1bc39f29049206f5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12074552080723535297049 : Int) * (15952651095590976902058440963886981704791487470871 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-192621116479324615131149177389093711690875798197139709775523210719759679 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P00AtanDown ^ 2)) * q11EdgeS003G020082P00AtanH3) = N3.frac (-192621116479324615131149177389093711690875798197139709775523210719759679) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-192621116479324615131149177389093711690875798197139709775523210719759679 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135084118405538970302258161670259257160261881068436961226486061445932924357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082P00AtanDown ^ 2)) * q11EdgeS003G020082P00AtanH3)) = N3.frac (135084118405538970302258161670259257160261881068436961226486061445932924357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135084118405538970302258161670259257160261881068436961226486061445932924357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135084118405538970302258161670259257160261881068436961226486061445932924357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082P00AtanDown ^ 2)) * q11EdgeS003G020082P00AtanH3)) = q11EdgeS003G020082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P00AtanDown ^ 2) 2 3 q11EdgeS003G020082P00AtanH3 q11EdgeS003G020082P00AtanH2 q11EdgeS003G020082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7990cc244fc557f9 : q11EdgeS003G020082P00AtanH1 = N3.frac (817461768160651466766719326549825978714031429046257615551080129999868193364036497286527689743614281) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G020082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P00AtanH1_exact : hsum (-q11EdgeS003G020082P00AtanDown ^ 2) 1 5 = q11EdgeS003G020082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G020082P00AtanDown = N3.frac (-109884266757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109884266757 : Int) * (-109884266757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12074552080723535297049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P00AtanDown ^ 2) = (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) := pow_two q11EdgeS003G020082P00AtanDown
  have hBridge8 : (q11EdgeS003G020082P00AtanDown ^ 2) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P00AtanDown ^ 2)) = N3.frac (-12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P00AtanH1 = N3.frac (817461768160651466766719326549825978714031429046257615551080129999868193364036497286527689743614281) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7990cc244fc557f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P00AtanH2 = N3.frac (135084118405538970302258161670259257160261881068436961226486061445932924357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_58171cf5c8285ff5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12074552080723535297049 : Int) * (135084118405538970302258161670259257160261881068436961226486061445932924357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1631080222966304985121343441817195136003270687017900292843629670562133687170038157437571242322493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P00AtanDown ^ 2)) * q11EdgeS003G020082P00AtanH2) = N3.frac (-1631080222966304985121343441817195136003270687017900292843629670562133687170038157437571242322493) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1631080222966304985121343441817195136003270687017900292843629670562133687170038157437571242322493 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817461768160651466766719326549825978714031429046257615551080129999868193364036497286527689743614281 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082P00AtanDown ^ 2)) * q11EdgeS003G020082P00AtanH2)) = N3.frac (817461768160651466766719326549825978714031429046257615551080129999868193364036497286527689743614281) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817461768160651466766719326549825978714031429046257615551080129999868193364036497286527689743614281 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817461768160651466766719326549825978714031429046257615551080129999868193364036497286527689743614281 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082P00AtanDown ^ 2)) * q11EdgeS003G020082P00AtanH2)) = q11EdgeS003G020082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P00AtanDown ^ 2) 1 4 q11EdgeS003G020082P00AtanH2 q11EdgeS003G020082P00AtanH1 q11EdgeS003G020082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8a93d5afa471bc7f : q11EdgeS003G020082P00AtanH0 = N3.frac (990876041498907762222377061404983299512122736409723060376768038634627298443949918180705643549576652510212499826356380430837) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G020082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P00AtanH0_exact : hsum (-q11EdgeS003G020082P00AtanDown ^ 2) 0 6 = q11EdgeS003G020082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G020082P00AtanDown = N3.frac (-109884266757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109884266757 : Int) * (-109884266757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12074552080723535297049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P00AtanDown ^ 2) = (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) := pow_two q11EdgeS003G020082P00AtanDown
  have hBridge8 : (q11EdgeS003G020082P00AtanDown ^ 2) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P00AtanDown ^ 2)) = N3.frac (-12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P00AtanH0 = N3.frac (990876041498907762222377061404983299512122736409723060376768038634627298443949918180705643549576652510212499826356380430837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a93d5afa471bc7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P00AtanH1 = N3.frac (817461768160651466766719326549825978714031429046257615551080129999868193364036497286527689743614281) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7990cc244fc557f9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12074552080723535297049 : Int) * (817461768160651466766719326549825978714031429046257615551080129999868193364036497286527689743614281 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3290161564552044795151819816176272104813993829527992063035813633522036032533941751707817463276412592610221383151404518923 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P00AtanDown ^ 2)) * q11EdgeS003G020082P00AtanH1) = N3.frac (-3290161564552044795151819816176272104813993829527992063035813633522036032533941751707817463276412592610221383151404518923) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3290161564552044795151819816176272104813993829527992063035813633522036032533941751707817463276412592610221383151404518923 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990876041498907762222377061404983299512122736409723060376768038634627298443949918180705643549576652510212499826356380430837 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082P00AtanDown ^ 2)) * q11EdgeS003G020082P00AtanH1)) = N3.frac (990876041498907762222377061404983299512122736409723060376768038634627298443949918180705643549576652510212499826356380430837) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990876041498907762222377061404983299512122736409723060376768038634627298443949918180705643549576652510212499826356380430837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990876041498907762222377061404983299512122736409723060376768038634627298443949918180705643549576652510212499826356380430837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082P00AtanDown ^ 2)) * q11EdgeS003G020082P00AtanH1)) = q11EdgeS003G020082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P00AtanDown ^ 2) 0 5 q11EdgeS003G020082P00AtanH1 q11EdgeS003G020082P00AtanH0 q11EdgeS003G020082P00AtanH1_exact hBridge33
theorem q11EdgeS003G020082P00AtanP0_exact : (q11EdgeS003G020082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G020082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G020082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f12479330925aa03 : q11EdgeS003G020082P00AtanP1 = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G020082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P00AtanP1_exact : (q11EdgeS003G020082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G020082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G020082P00AtanP1 = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f12479330925aa03
  have hBridge2 : q11EdgeS003G020082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082P00AtanDown = N3.frac (-109884266757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109884266757 : Int) * (-109884266757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12074552080723535297049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P00AtanDown ^ 2) = (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) := pow_two q11EdgeS003G020082P00AtanDown
  have hBridge10 : (q11EdgeS003G020082P00AtanDown ^ 2) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12074552080723535297049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12074552080723535297049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P00AtanP0 * (q11EdgeS003G020082P00AtanDown ^ 2)) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12074552080723535297049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12074552080723535297049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P00AtanP0 * (q11EdgeS003G020082P00AtanDown ^ 2)) = q11EdgeS003G020082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P00AtanDown ^ 2) 0 q11EdgeS003G020082P00AtanP0 q11EdgeS003G020082P00AtanP1 q11EdgeS003G020082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d9d01738dc3edc2d : q11EdgeS003G020082P00AtanP2 = N3.frac (145794807950105055652396344949915784668108401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G020082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P00AtanP2_exact : (q11EdgeS003G020082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G020082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G020082P00AtanP2 = N3.frac (145794807950105055652396344949915784668108401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d9d01738dc3edc2d
  have hBridge2 : q11EdgeS003G020082P00AtanP1 = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f12479330925aa03
  have hBridge3 : q11EdgeS003G020082P00AtanDown = N3.frac (-109884266757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109884266757 : Int) * (-109884266757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12074552080723535297049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P00AtanDown ^ 2) = (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) := pow_two q11EdgeS003G020082P00AtanDown
  have hBridge10 : (q11EdgeS003G020082P00AtanDown ^ 2) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12074552080723535297049 : Int) * (12074552080723535297049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (145794807950105055652396344949915784668108401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P00AtanP1 * (q11EdgeS003G020082P00AtanDown ^ 2)) = N3.frac (145794807950105055652396344949915784668108401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (145794807950105055652396344949915784668108401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (145794807950105055652396344949915784668108401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P00AtanP1 * (q11EdgeS003G020082P00AtanDown ^ 2)) = q11EdgeS003G020082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P00AtanDown ^ 2) 1 q11EdgeS003G020082P00AtanP1 q11EdgeS003G020082P00AtanP2 q11EdgeS003G020082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_adc9467621d58153 : q11EdgeS003G020082P00AtanP3 = N3.frac (1760407001692629225624539212111616399521159591247397811794467408649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G020082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P00AtanP3_exact : (q11EdgeS003G020082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G020082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G020082P00AtanP3 = N3.frac (1760407001692629225624539212111616399521159591247397811794467408649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_adc9467621d58153
  have hBridge2 : q11EdgeS003G020082P00AtanP2 = N3.frac (145794807950105055652396344949915784668108401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d9d01738dc3edc2d
  have hBridge3 : q11EdgeS003G020082P00AtanDown = N3.frac (-109884266757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109884266757 : Int) * (-109884266757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12074552080723535297049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P00AtanDown ^ 2) = (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) := pow_two q11EdgeS003G020082P00AtanDown
  have hBridge10 : (q11EdgeS003G020082P00AtanDown ^ 2) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (145794807950105055652396344949915784668108401 : Int) * (12074552080723535297049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1760407001692629225624539212111616399521159591247397811794467408649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P00AtanP2 * (q11EdgeS003G020082P00AtanDown ^ 2)) = N3.frac (1760407001692629225624539212111616399521159591247397811794467408649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1760407001692629225624539212111616399521159591247397811794467408649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1760407001692629225624539212111616399521159591247397811794467408649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P00AtanP2 * (q11EdgeS003G020082P00AtanDown ^ 2)) = q11EdgeS003G020082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P00AtanDown ^ 2) 2 q11EdgeS003G020082P00AtanP2 q11EdgeS003G020082P00AtanP3 q11EdgeS003G020082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_38f8d0a6dec95a51 : q11EdgeS003G020082P00AtanP4 = N3.frac (21256126025208016339830385175199948810379255336679299109204456377799975512171603486776801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G020082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P00AtanP4_exact : (q11EdgeS003G020082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G020082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G020082P00AtanP4 = N3.frac (21256126025208016339830385175199948810379255336679299109204456377799975512171603486776801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_38f8d0a6dec95a51
  have hBridge2 : q11EdgeS003G020082P00AtanP3 = N3.frac (1760407001692629225624539212111616399521159591247397811794467408649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_adc9467621d58153
  have hBridge3 : q11EdgeS003G020082P00AtanDown = N3.frac (-109884266757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109884266757 : Int) * (-109884266757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12074552080723535297049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P00AtanDown ^ 2) = (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) := pow_two q11EdgeS003G020082P00AtanDown
  have hBridge10 : (q11EdgeS003G020082P00AtanDown ^ 2) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1760407001692629225624539212111616399521159591247397811794467408649 : Int) * (12074552080723535297049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (21256126025208016339830385175199948810379255336679299109204456377799975512171603486776801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P00AtanP3 * (q11EdgeS003G020082P00AtanDown ^ 2)) = N3.frac (21256126025208016339830385175199948810379255336679299109204456377799975512171603486776801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21256126025208016339830385175199948810379255336679299109204456377799975512171603486776801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (21256126025208016339830385175199948810379255336679299109204456377799975512171603486776801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P00AtanP3 * (q11EdgeS003G020082P00AtanDown ^ 2)) = q11EdgeS003G020082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P00AtanDown ^ 2) 3 q11EdgeS003G020082P00AtanP3 q11EdgeS003G020082P00AtanP4 q11EdgeS003G020082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9705466bc579b578 : q11EdgeS003G020082P00AtanP5 = N3.frac (256658200725797143586532825928866929792272743984839480036358491088061327579826768049500082054163776855096960249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G020082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P00AtanP5_exact : (q11EdgeS003G020082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G020082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G020082P00AtanP5 = N3.frac (256658200725797143586532825928866929792272743984839480036358491088061327579826768049500082054163776855096960249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9705466bc579b578
  have hBridge2 : q11EdgeS003G020082P00AtanP4 = N3.frac (21256126025208016339830385175199948810379255336679299109204456377799975512171603486776801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_38f8d0a6dec95a51
  have hBridge3 : q11EdgeS003G020082P00AtanDown = N3.frac (-109884266757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109884266757 : Int) * (-109884266757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12074552080723535297049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P00AtanDown ^ 2) = (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) := pow_two q11EdgeS003G020082P00AtanDown
  have hBridge10 : (q11EdgeS003G020082P00AtanDown ^ 2) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21256126025208016339830385175199948810379255336679299109204456377799975512171603486776801 : Int) * (12074552080723535297049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (256658200725797143586532825928866929792272743984839480036358491088061327579826768049500082054163776855096960249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P00AtanP4 * (q11EdgeS003G020082P00AtanDown ^ 2)) = N3.frac (256658200725797143586532825928866929792272743984839480036358491088061327579826768049500082054163776855096960249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (256658200725797143586532825928866929792272743984839480036358491088061327579826768049500082054163776855096960249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (256658200725797143586532825928866929792272743984839480036358491088061327579826768049500082054163776855096960249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P00AtanP4 * (q11EdgeS003G020082P00AtanDown ^ 2)) = q11EdgeS003G020082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P00AtanDown ^ 2) 4 q11EdgeS003G020082P00AtanP4 q11EdgeS003G020082P00AtanP5 q11EdgeS003G020082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c6c3aed7b591d4ab : q11EdgeS003G020082P00AtanP6 = N3.frac (3099032811608432677253030096989875852610932972200695719823028055333701712266212540059768015607930568691376122370388598083457160005201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G020082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P00AtanP6_exact : (q11EdgeS003G020082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G020082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G020082P00AtanP6 = N3.frac (3099032811608432677253030096989875852610932972200695719823028055333701712266212540059768015607930568691376122370388598083457160005201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c6c3aed7b591d4ab
  have hBridge2 : q11EdgeS003G020082P00AtanP5 = N3.frac (256658200725797143586532825928866929792272743984839480036358491088061327579826768049500082054163776855096960249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9705466bc579b578
  have hBridge3 : q11EdgeS003G020082P00AtanDown = N3.frac (-109884266757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109884266757 : Int) * (-109884266757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12074552080723535297049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P00AtanDown ^ 2) = (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanDown) := pow_two q11EdgeS003G020082P00AtanDown
  have hBridge10 : (q11EdgeS003G020082P00AtanDown ^ 2) = N3.frac (12074552080723535297049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (256658200725797143586532825928866929792272743984839480036358491088061327579826768049500082054163776855096960249 : Int) * (12074552080723535297049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3099032811608432677253030096989875852610932972200695719823028055333701712266212540059768015607930568691376122370388598083457160005201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P00AtanP5 * (q11EdgeS003G020082P00AtanDown ^ 2)) = N3.frac (3099032811608432677253030096989875852610932972200695719823028055333701712266212540059768015607930568691376122370388598083457160005201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3099032811608432677253030096989875852610932972200695719823028055333701712266212540059768015607930568691376122370388598083457160005201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3099032811608432677253030096989875852610932972200695719823028055333701712266212540059768015607930568691376122370388598083457160005201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P00AtanP5 * (q11EdgeS003G020082P00AtanDown ^ 2)) = q11EdgeS003G020082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P00AtanDown ^ 2) 5 q11EdgeS003G020082P00AtanP5 q11EdgeS003G020082P00AtanP6 q11EdgeS003G020082P00AtanP5_exact hBridge19
def q11EdgeS003G020082P00AtanSeries : QI := ⟨((-1711188479266719366767442862103323553963464587502718022792196767308686361783016125512854957222823752407339645333946560863109481504842205320694726657975213090837 : Rat) / (5005 * 2 ^ 520)), ((-1711188479250832803363028523893504440141573367614740497406446586650996404454390026714647775612654131066546907264047817300445145954230931725970418073609850329067 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G020082P00AtanShifted : QI := ⟨((238164732614028310127391810967822593284256221609338409103960720241127112617754259945578542966572345373489288340279894608087307573307398737312727537936327930473187146760521211 : Rat) / (477313995361328125 * 2 ^ 520)), ((238164732615543370880143414141915154571695151490184422977841459866572211580790357320631073755287220583456534307325614099123312935734693972870293621301190807751699435006392837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G020082P00AtanPositive : QI := ⟨((2335321153880067399116853100065351340642686272280029639009689909763718583328620937413658475989144707359507557470213618613124377670902205516807903265211580763746624979676497403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2335321153881582459877796363235703996959833209377186719761992796109386451927338971437371581603362280643070186843304913257430476960358719830066035533082521837141091908214782469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G020082P00AtanValue : QI := ⟨((195909068221 : Rat) / 137438953472), ((783636272885 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_04686a8b675644e2 : q11EdgeS003G020082P00AtanSeries.lo = N3.frac (-1711188479266719366767442862103323553963464587502718022792196767308686361783016125512854957222823752407339645333946560863109481504842205320694726657975213090837) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a8d43fdd73a236a : q11EdgeS003G020082P00AtanSeries.hi = N3.frac (-1711188479250832803363028523893504440141573367614740497406446586650996404454390026714647775612654131066546907264047817300445145954230931725970418073609850329067) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P00AtanSeries_exact : atser q11EdgeS003G020082P00AtanRatio = q11EdgeS003G020082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G020082P00AtanRatio q11EdgeS003G020082P00AtanDown q11EdgeS003G020082P00AtanUp q11EdgeS003G020082P00AtanH0 q11EdgeS003G020082P00AtanP6 q11EdgeS003G020082P00AtanSeries
    q11EdgeS003G020082P00AtanDown_exact q11EdgeS003G020082P00AtanUp_exact q11EdgeS003G020082P00AtanH0_exact q11EdgeS003G020082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P00AtanDown = N3.frac (-109884266757) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G020082P00AtanUp = N3.frac (-27471066689) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G020082P00AtanH0 = N3.frac (990876041498907762222377061404983299512122736409723060376768038634627298443949918180705643549576652510212499826356380430837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a93d5afa471bc7f
  have hBridge7 : q11EdgeS003G020082P00AtanP6 = N3.frac (3099032811608432677253030096989875852610932972200695719823028055333701712266212540059768015607930568691376122370388598083457160005201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c6c3aed7b591d4ab
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-109884266757 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109884266756 rfl
  have hBridge11 : q11EdgeS003G020082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-109884266757 : Int) * (990876041498907762222377061404983299512122736409723060376768038634627298443949918180705643549576652510212499826356380430837 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-108881687267186182668181608170062954092720122722970805214935196082839068119489243822116983066297037238851283997675160686611067496785609 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanH0) = N3.frac (-108881687267186182668181608170062954092720122722970805214935196082839068119489243822116983066297037238851283997675160686611067496785609) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G020082P00AtanDown) = N3.frac (109884266757) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-109884266757) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (109884266757 : Int) * (3099032811608432677253030096989875852610932972200695719823028055333701712266212540059768015607930568691376122370388598083457160005201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (340534948159476742537947645164185100916612573651948113818021747663783435602928157749986097350598382134817886235968055869553865518793138191403157 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G020082P00AtanDown) * q11EdgeS003G020082P00AtanP6) = N3.frac (340534948159476742537947645164185100916612573651948113818021747663783435602928157749986097350598382134817886235968055869553865518793138191403157) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (340534948159476742537947645164185100916612573651948113818021747663783435602928157749986097350598382134817886235968055869553865518793138191403157 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (340534948159476742537947645164185100916612573651948113818021747663783435602928157749986097350598382134817886235968055869553865518793138191403157 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G020082P00AtanDown) * q11EdgeS003G020082P00AtanP6) / (13 : Rat)) = N3.frac (340534948159476742537947645164185100916612573651948113818021747663783435602928157749986097350598382134817886235968055869553865518793138191403157) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-108881687267186182668181608170062954092720122722970805214935196082839068119489243822116983066297037238851283997675160686611067496785609 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (340534948159476742537947645164185100916612573651948113818021747663783435602928157749986097350598382134817886235968055869553865518793138191403157 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1711188479266719366767442862103323553963464587502718022792196767308686361783016125512854957222823752407339645333946560863109481504842205320694726657975213090837 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanH0) - (((-q11EdgeS003G020082P00AtanDown) * q11EdgeS003G020082P00AtanP6) / (13 : Rat))) = N3.frac (-1711188479266719366767442862103323553963464587502718022792196767308686361783016125512854957222823752407339645333946560863109481504842205320694726657975213090837) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-108881687267186182668181608170062954092720122722970805214935196082839068119489243822116983066297037238851283997675160686611067496785609 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (340534948159476742537947645164185100916612573651948113818021747663783435602928157749986097350598382134817886235968055869553865518793138191403157 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1711188479266457154857360065011569334276688164975012231110484767261046485037315012267440702541356263112379684579702751090707786101822648844245255941567832659947 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanH0) + (((-q11EdgeS003G020082P00AtanDown) * q11EdgeS003G020082P00AtanP6) / (13 : Rat))) = N3.frac (-1711188479266457154857360065011569334276688164975012231110484767261046485037315012267440702541356263112379684579702751090707786101822648844245255941567832659947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-27471066689 : Int) * 1099511627776 - (-109884266757 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G020082P00AtanUp - q11EdgeS003G020082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1711188479266457154857360065011569334276688164975012231110484767261046485037315012267440702541356263112379684579702751090707786101822648844245255941567832659947 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1711188479250832803363028523893504440141573367614740497406446586650996404454390026714647775612654131066546907264047817300445145954230931725970418073609850329067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanH0) + (((-q11EdgeS003G020082P00AtanDown) * q11EdgeS003G020082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G020082P00AtanUp - q11EdgeS003G020082P00AtanDown)) = N3.frac (-1711188479250832803363028523893504440141573367614740497406446586650996404454390026714647775612654131066546907264047817300445145954230931725970418073609850329067) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G020082P00AtanSeries.lo = N3.frac (-1711188479266719366767442862103323553963464587502718022792196767308686361783016125512854957222823752407339645333946560863109481504842205320694726657975213090837) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04686a8b675644e2
  have hBridge53 : q11EdgeS003G020082P00AtanSeries.hi = N3.frac (-1711188479250832803363028523893504440141573367614740497406446586650996404454390026714647775612654131066546907264047817300445145954230931725970418073609850329067) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a8d43fdd73a236a
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1711188479266719366767442862103323553963464587502718022792196767308686361783016125512854957222823752407339645333946560863109481504842205320694726657975213090837 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1711188479266719366767442862103323553963464587502718022792196767308686361783016125512854957222823752407339645333946560863109481504842205320694726657975213090837 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanH0) - (((-q11EdgeS003G020082P00AtanDown) * q11EdgeS003G020082P00AtanP6) / (13 : Rat))) = q11EdgeS003G020082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1711188479250832803363028523893504440141573367614740497406446586650996404454390026714647775612654131066546907264047817300445145954230931725970418073609850329067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1711188479250832803363028523893504440141573367614740497406446586650996404454390026714647775612654131066546907264047817300445145954230931725970418073609850329067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G020082P00AtanDown * q11EdgeS003G020082P00AtanH0) + (((-q11EdgeS003G020082P00AtanDown) * q11EdgeS003G020082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G020082P00AtanUp - q11EdgeS003G020082P00AtanDown)) = q11EdgeS003G020082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d92e01241d97898b : q11EdgeS003G020082P00AtanShifted.lo = N3.frac (238164732614028310127391810967822593284256221609338409103960720241127112617754259945578542966572345373489288340279894608087307573307398737312727537936327930473187146760521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f8444625b2ca46f0 : q11EdgeS003G020082P00AtanShifted.hi = N3.frac (238164732615543370880143414141915154571695151490184422977841459866572211580790357320631073755287220583456534307325614099123312935734693972870293621301190807751699435006392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P00AtanShifted_exact : atanS q11EdgeS003G020082P00AtanReduced = q11EdgeS003G020082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G020082P00AtanReduced q11EdgeS003G020082P00AtanRatio q11EdgeS003G020082P00AtanIndex q11EdgeS003G020082P00AtanSeries q11EdgeS003G020082P00AtanShifted
    q11EdgeS003G020082P00AtanIndex_exact q11EdgeS003G020082P00AtanRatio_exact q11EdgeS003G020082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G020082P00AtanSeries.lo = N3.frac (-1711188479266719366767442862103323553963464587502718022792196767308686361783016125512854957222823752407339645333946560863109481504842205320694726657975213090837) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04686a8b675644e2
  have hBridge9 : q11EdgeS003G020082P00AtanSeries.hi = N3.frac (-1711188479250832803363028523893504440141573367614740497406446586650996404454390026714647775612654131066546907264047817300445145954230931725970418073609850329067) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a8d43fdd73a236a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1711188479266719366767442862103323553963464587502718022792196767308686361783016125512854957222823752407339645333946560863109481504842205320694726657975213090837 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (238164732614028310127391810967822593284256221609338409103960720241127112617754259945578542966572345373489288340279894608087307573307398737312727537936327930473187146760521211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G020082P00AtanSeries.lo) = N3.frac (238164732614028310127391810967822593284256221609338409103960720241127112617754259945578542966572345373489288340279894608087307573307398737312727537936327930473187146760521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1711188479250832803363028523893504440141573367614740497406446586650996404454390026714647775612654131066546907264047817300445145954230931725970418073609850329067 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (238164732615543370880143414141915154571695151490184422977841459866572211580790357320631073755287220583456534307325614099123312935734693972870293621301190807751699435006392837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G020082P00AtanSeries.hi) = N3.frac (238164732615543370880143414141915154571695151490184422977841459866572211580790357320631073755287220583456534307325614099123312935734693972870293621301190807751699435006392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G020082P00AtanShifted.lo = N3.frac (238164732614028310127391810967822593284256221609338409103960720241127112617754259945578542966572345373489288340279894608087307573307398737312727537936327930473187146760521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d92e01241d97898b
  have hBridge21 : q11EdgeS003G020082P00AtanShifted.hi = N3.frac (238164732615543370880143414141915154571695151490184422977841459866572211580790357320631073755287220583456534307325614099123312935734693972870293621301190807751699435006392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8444625b2ca46f0
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (238164732614028310127391810967822593284256221609338409103960720241127112617754259945578542966572345373489288340279894608087307573307398737312727537936327930473187146760521211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (238164732614028310127391810967822593284256221609338409103960720241127112617754259945578542966572345373489288340279894608087307573307398737312727537936327930473187146760521211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G020082P00AtanSeries.lo) = q11EdgeS003G020082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (238164732615543370880143414141915154571695151490184422977841459866572211580790357320631073755287220583456534307325614099123312935734693972870293621301190807751699435006392837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (238164732615543370880143414141915154571695151490184422977841459866572211580790357320631073755287220583456534307325614099123312935734693972870293621301190807751699435006392837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G020082P00AtanSeries.hi) = q11EdgeS003G020082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G020082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7fed277683318ce8 : q11EdgeS003G020082P00AtanPositive.lo = N3.frac (2335321153880067399116853100065351340642686272280029639009689909763718583328620937413658475989144707359507557470213618613124377670902205516807903265211580763746624979676497403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e718f250c0123a6 : q11EdgeS003G020082P00AtanPositive.hi = N3.frac (2335321153881582459877796363235703996959833209377186719761992796109386451927338971437371581603362280643070186843304913257430476960358719830066035533082521837141091908214782469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P00AtanPositive_exact : atanP q11EdgeS003G020082P00AtanMagnitude = q11EdgeS003G020082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G020082P00AtanMagnitude q11EdgeS003G020082P00AtanReduced q11EdgeS003G020082P00AtanShifted q11EdgeS003G020082P00AtanPositive
    q11EdgeS003G020082P00AtanReduced_exact q11EdgeS003G020082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P00AtanMagnitude = N3.frac (2686058803150910145519) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (1 : Int) * 393247049725000000000 < (2686058803150910145519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2292811753425910145518 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G020082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G020082P00AtanShifted.lo = N3.frac (238164732614028310127391810967822593284256221609338409103960720241127112617754259945578542966572345373489288340279894608087307573307398737312727537936327930473187146760521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d92e01241d97898b
  have hBridge24 : q11EdgeS003G020082P00AtanShifted.hi = N3.frac (238164732615543370880143414141915154571695151490184422977841459866572211580790357320631073755287220583456534307325614099123312935734693972870293621301190807751699435006392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8444625b2ca46f0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (238164732615543370880143414141915154571695151490184422977841459866572211580790357320631073755287220583456534307325614099123312935734693972870293621301190807751699435006392837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2335321153880067399116853100065351340642686272280029639009689909763718583328620937413658475989144707359507557470213618613124377670902205516807903265211580763746624979676497403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082P00AtanShifted.hi) = N3.frac (2335321153880067399116853100065351340642686272280029639009689909763718583328620937413658475989144707359507557470213618613124377670902205516807903265211580763746624979676497403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (238164732614028310127391810967822593284256221609338409103960720241127112617754259945578542966572345373489288340279894608087307573307398737312727537936327930473187146760521211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2335321153881582459877796363235703996959833209377186719761992796109386451927338971437371581603362280643070186843304913257430476960358719830066035533082521837141091908214782469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082P00AtanShifted.lo) = N3.frac (2335321153881582459877796363235703996959833209377186719761992796109386451927338971437371581603362280643070186843304913257430476960358719830066035533082521837141091908214782469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G020082P00AtanPositive.lo = N3.frac (2335321153880067399116853100065351340642686272280029639009689909763718583328620937413658475989144707359507557470213618613124377670902205516807903265211580763746624979676497403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fed277683318ce8
  have hBridge46 : q11EdgeS003G020082P00AtanPositive.hi = N3.frac (2335321153881582459877796363235703996959833209377186719761992796109386451927338971437371581603362280643070186843304913257430476960358719830066035533082521837141091908214782469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e718f250c0123a6
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2335321153880067399116853100065351340642686272280029639009689909763718583328620937413658475989144707359507557470213618613124377670902205516807903265211580763746624979676497403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2335321153880067399116853100065351340642686272280029639009689909763718583328620937413658475989144707359507557470213618613124377670902205516807903265211580763746624979676497403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082P00AtanShifted.hi) = q11EdgeS003G020082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2335321153881582459877796363235703996959833209377186719761992796109386451927338971437371581603362280643070186843304913257430476960358719830066035533082521837141091908214782469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2335321153881582459877796363235703996959833209377186719761992796109386451927338971437371581603362280643070186843304913257430476960358719830066035533082521837141091908214782469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082P00AtanShifted.lo) = q11EdgeS003G020082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G020082P00AtanValue_exact : atanI q11EdgeS003G020082P00AtanArgument = q11EdgeS003G020082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G020082P00AtanArgument q11EdgeS003G020082P00AtanMagnitude q11EdgeS003G020082P00AtanPositive q11EdgeS003G020082P00AtanValue
    q11EdgeS003G020082P00AtanMagnitude_exact q11EdgeS003G020082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P00AtanArgument = N3.frac (2686058803150910145519) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (0 : Int) * 393247049725000000000 ≤ (2686058803150910145519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2686058803150910145519 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G020082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082P00AtanPositive.lo = N3.frac (2335321153880067399116853100065351340642686272280029639009689909763718583328620937413658475989144707359507557470213618613124377670902205516807903265211580763746624979676497403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fed277683318ce8
  have hBridge10 : q11EdgeS003G020082P00AtanPositive.hi = N3.frac (2335321153881582459877796363235703996959833209377186719761992796109386451927338971437371581603362280643070186843304913257430476960358719830066035533082521837141091908214782469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e718f250c0123a6
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1567272545768 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2335321153880067399116853100065351340642686272280029639009689909763718583328620937413658475989144707359507557470213618613124377670902205516807903265211580763746624979676497403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1510585027547404967134096460027281784874572286062072905557316282459507193665456077149626435389941520736322590007763368917557199028065284093626589477476535830328577462766665728 rfl
  have hInt13 : (2335321153880067399116853100065351340642686272280029639009689909763718583328620937413658475989144707359507557470213618613124377670902205516807903265211580763746624979676497403 : Int) * 1099511627776 < ((1567272545768 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 127746971704614038807504983234931590809857057982481021579071047272607771435083537569450245819173509917696195398080446622556037873150355129564338581006152169671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G020082P00AtanPositive.lo) = N3.frac (1567272545768) 1099511627776 := root129_rdn_cert (1567272545768 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1567272545770 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2335321153881582459877796363235703996959833209377186719761992796109386451927338971437371581603362280643070186843304913257430476960358719830066035533082521837141091908214782469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1538079951739658454808094547996786517058005061946344204929331361564333964824264199943118043815342336532503592018149713132853009064341432786724546915920866179257458715938258943 rfl
  have hInt17 : (2335321153881582459877796363235703996959833209377186719761992796109386451927338971437371581603362280643070186843304913257430476960358719830066035533082521837141091908214782469 : Int) * 1099511627776 ≤ (1567272545770 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 100252047512360551133506895265426858626424282098209722207055968167781000276275414775958637393772694121515193387694102407260227836874206436466381142561821820742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G020082P00AtanPositive.hi) = N3.frac (1567272545770) 1099511627776 := root129_rup_cert (1567272545770 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G020082P00AtanValue.lo = N3.frac (195909068221) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G020082P00AtanValue.hi = N3.frac (783636272885) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1567272545768 : Int) * 137438953472 = (195909068221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G020082P00AtanPositive.lo) = q11EdgeS003G020082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1567272545770 : Int) * 549755813888 = (783636272885 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G020082P00AtanPositive.hi) = q11EdgeS003G020082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G020082P00 : EV := ⟨⟨((-79945393383 : Rat) / 1099511627776), ((-79945393379 : Rat) / 1099511627776)⟩, ⟨((832152233741 : Rat) / 1099511627776), ((416076116871 : Rat) / 549755813888)⟩, ⟨((195909068221 : Rat) / 137438953472), ((783636272885 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G020082P00AtU_exact : edge q11EdgeS003G020082P00U q11EdgeS003G020082Y = q11EdgeS003G020082P00 := by
  refine q11Edge082_exact q11EdgeS003G020082P00U q11EdgeS003G020082Y q11EdgeS003G020082P00LogArgument q11EdgeS003G020082P00AtanArgument q11EdgeS003G020082P00LogValue q11EdgeS003G020082P00AtanValue q11EdgeS003G020082P00
    q11EdgeS003G020082P00LogArgument_exact q11EdgeS003G020082P00AtanArgument_exact q11EdgeS003G020082P00LogValue_exact q11EdgeS003G020082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P00U = N3.frac (2686058803150910145519) (1273591196524462405000) := rfl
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
  have hInt18 : (0 : Int) * 1273591196524462405000 ≤ (2686058803150910145519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2686058803150910145519 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G020082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254718239304892481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254718239304892480 rfl
  have hInt22 : (0 : Int) * 254718239304892481 ≤ (78649409945000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78649409945000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G020082P00LogValue.lo = N3.frac (832152233741) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G020082P00LogValue.hi = N3.frac (416076116871) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (832152233741 : Int) * (1099511627776 : Int) = (832152233741 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P00LogValue.lo) = N3.frac (832152233741) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (416076116871 : Int) * (549755813888 : Int) = (416076116871 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P00LogValue.hi) = N3.frac (416076116871) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G020082P00AtanValue.lo = N3.frac (195909068221) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G020082P00AtanValue.hi = N3.frac (783636272885) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((832152233741 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-267359394035 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P00LogValue.lo) - (1 : Rat)) = N3.frac (-267359394035) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (280065665922359034544973152256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2686058803150910145519 : Int) * (-267359394035 : Int) * (280065665922359034544973152256000 : Int) = (-143628610790560937032938702115833 : Int) * 1273591196524462405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P00LogValue.lo) - (1 : Rat))) = N3.frac (-143628610790560937032938702115833) (280065665922359034544973152256000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (547003253754607489345650688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (78649409945000000 : Int) * (195909068221 : Int) * (547003253754607489345650688 : Int) = (240752072163381263403828125 : Int) * 254718239304892481 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G020082Y * q11EdgeS003G020082P00AtanValue.lo) = N3.frac (240752072163381263403828125) (547003253754607489345650688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (280065665922359034544973152256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (547003253754607489345650688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (280065665922359034544973152256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-143628610790560937032938702115833 : Int) * 547003253754607489345650688 + (240752072163381263403828125 : Int) * 280065665922359034544973152256000) * (280065665922359034544973152256000 : Int) = (-20363549842909730170178702115833 : Int) * 280065665922359034544973152256000 * 547003253754607489345650688 := rfl
  have hBridge57 : ((q11EdgeS003G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P00AtanValue.lo)) = N3.frac (-20363549842909730170178702115833) (280065665922359034544973152256000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((416076116871 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-133679697017 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P00LogValue.hi) - (1 : Rat)) = N3.frac (-133679697017) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (700164164805897586362432880640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2686058803150910145519 : Int) * (-133679697017 : Int) * (700164164805897586362432880640000 : Int) = (-359071526975059313180771300216823 : Int) * 1273591196524462405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P00LogValue.hi) - (1 : Rat))) = N3.frac (-359071526975059313180771300216823) (700164164805897586362432880640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2188013015018429957382602752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (78649409945000000 : Int) * (783636272885 : Int) * (2188013015018429957382602752 : Int) = (963008288654753950645703125 : Int) * 254718239304892481 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G020082Y * q11EdgeS003G020082P00AtanValue.hi) = N3.frac (963008288654753950645703125) (2188013015018429957382602752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (700164164805897586362432880640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2188013015018429957382602752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (700164164805897586362432880640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-359071526975059313180771300216823 : Int) * 2188013015018429957382602752 + (963008288654753950645703125 : Int) * 700164164805897586362432880640000) * (700164164805897586362432880640000 : Int) = (-50908874605538048974146300216823 : Int) * 700164164805897586362432880640000 * 2188013015018429957382602752 := rfl
  have hBridge77 : ((q11EdgeS003G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P00AtanValue.hi)) = N3.frac (-50908874605538048974146300216823) (700164164805897586362432880640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (280065665922359034544973152256000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-79945393383 : Int) * 280065665922359034544973152256000 ≤ (-20363549842909730170178702115833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159464040419842806092916789870592 rfl
  have hInt80 : (-20363549842909730170178702115833 : Int) * 1099511627776 < ((-79945393383 : Int)+1) * 280065665922359034544973152256000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120601625502516228452056362385407 rfl
  have hBridge81 : (rdn ((q11EdgeS003G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P00AtanValue.lo))) = N3.frac (-79945393383) 1099511627776 := root129_rdn_cert (-79945393383 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (700164164805897586362432880640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-79945393379 : Int)-1) * 700164164805897586362432880640000 < (-50908874605538048974146300216823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207223753870414405244347693924351 rfl
  have hInt84 : (-50908874605538048974146300216823 : Int) * 1099511627776 ≤ (-79945393379 : Int) * 700164164805897586362432880640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 492940410935483181118085186715648 rfl
  have hBridge85 : (rup ((q11EdgeS003G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P00AtanValue.hi))) = N3.frac (-79945393379) 1099511627776 := root129_rup_cert (-79945393379 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G020082P00.g.lo = N3.frac (-79945393383) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-79945393383 : Int) * 1099511627776 = (-79945393383 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P00AtanValue.lo))) = q11EdgeS003G020082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G020082P00.g.hi = N3.frac (-79945393379) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-79945393379 : Int) * 1099511627776 = (-79945393379 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P00AtanValue.hi))) = q11EdgeS003G020082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G020082P00.l.lo = N3.frac (832152233741) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (832152233741 : Int) * 1099511627776 = (832152233741 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P00LogValue.lo) = q11EdgeS003G020082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G020082P00.l.hi = N3.frac (416076116871) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (416076116871 : Int) * 549755813888 = (416076116871 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P00LogValue.hi) = q11EdgeS003G020082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G020082P00.a.lo = N3.frac (195909068221) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (195909068221 : Int) * 137438953472 = (195909068221 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G020082P00AtanValue.lo = q11EdgeS003G020082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G020082P00.a.hi = N3.frac (783636272885) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (783636272885 : Int) * 549755813888 = (783636272885 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G020082P00AtanValue.hi = q11EdgeS003G020082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G020082P00_exact : edge (q11EdgeS003G020082X - pinnedEdge 0) q11EdgeS003G020082Y = q11EdgeS003G020082P00 := by
  rw [q11EdgeS003G020082P00U_exact]
  exact q11EdgeS003G020082P00AtU_exact

end Li2Lean.P0.Q11Data
end
