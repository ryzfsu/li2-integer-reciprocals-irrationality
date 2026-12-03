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
def q11EdgeS003G020082P07U : Rat := ((196458313274000692643 : Rat) / 159198899565557800625)
def q11EdgeS003G020082P07LogArgument : Rat := ((41012169512550031477771102711843754325449 : Rat) / 25344289622884559680578649597787250390625)
def q11EdgeS003G020082P07AtanArgument : Rat := ((196458313274000692643 : Rat) / 49155881215625000000)
theorem q11EdgeS003G020082P07U_exact : q11EdgeS003G020082X - pinnedEdge 7 = q11EdgeS003G020082P07U := by
  have hBridge1 : q11EdgeS003G020082X = N3.frac (3004456602282025746769) (1273591196524462405000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (159198899565557800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004456602282025746769 : Int) * 32 - (36 : Int) * 1273591196524462405000) * (159198899565557800625 : Int) = (196458313274000692643 : Int) * 1273591196524462405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G020082X - pinnedEdge 7) = N3.frac (196458313274000692643) (159198899565557800625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G020082P07U = N3.frac (196458313274000692643) (159198899565557800625) := rfl
  have hInt9 : (159198899565557800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (159198899565557800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (196458313274000692643 : Int) * 159198899565557800625 = (196458313274000692643 : Int) * 159198899565557800625 := rfl
  have hBridge12 : (q11EdgeS003G020082X - pinnedEdge 7) = q11EdgeS003G020082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G020082P07LogArgument_exact : q11EdgeS003G020082P07U ^ 2 + q11EdgeS003G020082Y ^ 2 = q11EdgeS003G020082P07LogArgument := by
  have hBridge1 : q11EdgeS003G020082P07U = N3.frac (196458313274000692643) (159198899565557800625) := rfl
  have hInt2 : (159198899565557800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (159198899565557800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25344289622884559680578649597787250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (196458313274000692643 : Int) * (196458313274000692643 : Int) * (25344289622884559680578649597787250390625 : Int) = (38595868854465396750026962086843754325449 : Int) * 159198899565557800625 * 159198899565557800625 := rfl
  have hBridge6 : (q11EdgeS003G020082P07U * q11EdgeS003G020082P07U) = N3.frac (38595868854465396750026962086843754325449) (25344289622884559680578649597787250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P07U ^ 2) = (q11EdgeS003G020082P07U * q11EdgeS003G020082P07U) := pow_two q11EdgeS003G020082P07U
  have hBridge8 : (q11EdgeS003G020082P07U ^ 2) = N3.frac (38595868854465396750026962086843754325449) (25344289622884559680578649597787250390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
  have hInt10 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64881381434584472782281342970335361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (78649409945000000 : Int) * (78649409945000000 : Int) * (64881381434584472782281342970335361 : Int) = (6185729684696664903025000000000000 : Int) * 254718239304892481 * 254718239304892481 := rfl
  have hBridge14 : (q11EdgeS003G020082Y * q11EdgeS003G020082Y) = N3.frac (6185729684696664903025000000000000) (64881381434584472782281342970335361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G020082Y ^ 2) = (q11EdgeS003G020082Y * q11EdgeS003G020082Y) := pow_two q11EdgeS003G020082Y
  have hBridge16 : (q11EdgeS003G020082Y ^ 2) = N3.frac (6185729684696664903025000000000000) (64881381434584472782281342970335361) := hBridge15.trans hBridge14
  have hInt17 : (25344289622884559680578649597787250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64881381434584472782281342970335361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25344289622884559680578649597787250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((38595868854465396750026962086843754325449 : Int) * 64881381434584472782281342970335361 + (6185729684696664903025000000000000 : Int) * 25344289622884559680578649597787250390625) * (25344289622884559680578649597787250390625 : Int) = (41012169512550031477771102711843754325449 : Int) * 25344289622884559680578649597787250390625 * 64881381434584472782281342970335361 := rfl
  have hBridge21 : ((q11EdgeS003G020082P07U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = N3.frac (41012169512550031477771102711843754325449) (25344289622884559680578649597787250390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G020082P07LogArgument = N3.frac (41012169512550031477771102711843754325449) (25344289622884559680578649597787250390625) := rfl
  have hInt23 : (25344289622884559680578649597787250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25344289622884559680578649597787250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41012169512550031477771102711843754325449 : Int) * 25344289622884559680578649597787250390625 = (41012169512550031477771102711843754325449 : Int) * 25344289622884559680578649597787250390625 := rfl
  have hBridge26 : ((q11EdgeS003G020082P07U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = q11EdgeS003G020082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G020082P07AtanArgument_exact : q11EdgeS003G020082P07U / q11EdgeS003G020082Y = q11EdgeS003G020082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G020082P07U = N3.frac (196458313274000692643) (159198899565557800625) := rfl
  have hBridge2 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
  have hInt3 : (159198899565557800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49155881215625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78649409945000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (196458313274000692643 : Int) * 254718239304892481 * (49155881215625000000 : Int) = (196458313274000692643 : Int) * 159198899565557800625 * (78649409945000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G020082P07U / q11EdgeS003G020082Y) = N3.frac (196458313274000692643) (49155881215625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G020082P07AtanArgument = N3.frac (196458313274000692643) (49155881215625000000) := rfl
  have hInt10 : (49155881215625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49155881215625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196458313274000692643 : Int) * 49155881215625000000 = (196458313274000692643 : Int) * 49155881215625000000 := rfl
  have hBridge13 : (q11EdgeS003G020082P07U / q11EdgeS003G020082Y) = q11EdgeS003G020082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G020082P07LogK : Int := 1
def q11EdgeS003G020082P07LogDown : Rat := ((889615726665 : Rat) / 1099511627776)
def q11EdgeS003G020082P07LogUp : Rat := ((444807863333 : Rat) / 549755813888)
def q11EdgeS003G020082P07LogY : Rat := ((-209895901111 : Rat) / 1989127354441)
theorem q11EdgeS003G020082P07LogK_exact : logRed q11EdgeS003G020082P07LogArgument = q11EdgeS003G020082P07LogK := by
  have hBridge1 : q11EdgeS003G020082P07LogArgument = N3.frac (41012169512550031477771102711843754325449) (25344289622884559680578649597787250390625) := rfl
  have hInt2 : (25344289622884559680578649597787250390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8256080640862658327330835635310475518924 : Int) * 41012169512550031477771102711843754325449 + (-13360002737918693190687309726157599826187 : Int) * 25344289622884559680578649597787250390625 = 1 := rfl
  have hBridge4 : q11EdgeS003G020082P07LogArgument.num = (41012169512550031477771102711843754325449 : Int) ∧ q11EdgeS003G020082P07LogArgument.den = (25344289622884559680578649597787250390625 : Nat) := N3.canonical hInt2 (8256080640862658327330835635310475518924) (-13360002737918693190687309726157599826187) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 41012169512550031477771102711843754325449 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (41012169512550031477771102711843754325449 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 41012169512550031477771102711843754325449 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 25344289622884559680578649597787250390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25344289622884559680578649597787250390625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25344289622884559680578649597787250390625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25344289622884559680578649597787250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25344289622884559680578649597787250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41012169512550031477771102711843754325449 : Int) * 1 * (25344289622884559680578649597787250390625 : Int) = (41012169512550031477771102711843754325449 : Int) * 25344289622884559680578649597787250390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G020082P07LogArgument / pow2z (0 : Int)) = N3.frac (41012169512550031477771102711843754325449) (25344289622884559680578649597787250390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25344289622884559680578649597787250390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25344289622884559680578649597787250390624 rfl
  have hInt41 : (4 : Int) * 25344289622884559680578649597787250390625 < (41012169512550031477771102711843754325449 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21659350046111855710998709744382261413846 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G020082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G020082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G020082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 41012169512550031477771102711843754325449 : Int) - (Nat.log2 25344289622884559680578649597787250390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G020082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G020082P07LogDown_exact : rdn (q11EdgeS003G020082P07LogArgument / pow2z q11EdgeS003G020082P07LogK) = q11EdgeS003G020082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G020082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G020082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P07LogArgument = N3.frac (41012169512550031477771102711843754325449) (25344289622884559680578649597787250390625) := rfl
  have hInt10 : (25344289622884559680578649597787250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50688579245769119361157299195574500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41012169512550031477771102711843754325449 : Int) * 1 * (50688579245769119361157299195574500781250 : Int) = (41012169512550031477771102711843754325449 : Int) * 25344289622884559680578649597787250390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P07LogArgument / pow2z q11EdgeS003G020082P07LogK) = N3.frac (41012169512550031477771102711843754325449) (50688579245769119361157299195574500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50688579245769119361157299195574500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (889615726665 : Int) * 50688579245769119361157299195574500781250 ≤ (41012169512550031477771102711843754325449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27792823471072603793984727897141895040174 rfl
  have hInt18 : (41012169512550031477771102711843754325449 : Int) * 1099511627776 < ((889615726665 : Int)+1) * 50688579245769119361157299195574500781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22895755774696515567172571298432605741075 rfl
  have hBridge19 : (rdn (q11EdgeS003G020082P07LogArgument / pow2z q11EdgeS003G020082P07LogK)) = N3.frac (889615726665) 1099511627776 := root129_rdn_cert (889615726665 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082P07LogDown = N3.frac (889615726665) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (889615726665 : Int) * 1099511627776 = (889615726665 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G020082P07LogArgument / pow2z q11EdgeS003G020082P07LogK)) = q11EdgeS003G020082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082P07LogUp_exact : rup (q11EdgeS003G020082P07LogArgument / pow2z q11EdgeS003G020082P07LogK) = q11EdgeS003G020082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G020082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G020082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P07LogArgument = N3.frac (41012169512550031477771102711843754325449) (25344289622884559680578649597787250390625) := rfl
  have hInt10 : (25344289622884559680578649597787250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50688579245769119361157299195574500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41012169512550031477771102711843754325449 : Int) * 1 * (50688579245769119361157299195574500781250 : Int) = (41012169512550031477771102711843754325449 : Int) * 25344289622884559680578649597787250390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P07LogArgument / pow2z q11EdgeS003G020082P07LogK) = N3.frac (41012169512550031477771102711843754325449) (50688579245769119361157299195574500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50688579245769119361157299195574500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((889615726666 : Int)-1) * 50688579245769119361157299195574500781250 < (41012169512550031477771102711843754325449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27792823471072603793984727897141895040173 rfl
  have hInt18 : (41012169512550031477771102711843754325449 : Int) * 1099511627776 ≤ (889615726666 : Int) * 50688579245769119361157299195574500781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22895755774696515567172571298432605741076 rfl
  have hBridge19 : (rup (q11EdgeS003G020082P07LogArgument / pow2z q11EdgeS003G020082P07LogK)) = N3.frac (889615726666) 1099511627776 := root129_rup_cert (889615726666 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082P07LogUp = N3.frac (444807863333) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (889615726666 : Int) * 549755813888 = (444807863333 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G020082P07LogArgument / pow2z q11EdgeS003G020082P07LogK)) = q11EdgeS003G020082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082P07LogY_exact : logCoordinate q11EdgeS003G020082P07LogDown = q11EdgeS003G020082P07LogY := by
  have hBridge1 : q11EdgeS003G020082P07LogDown = N3.frac (889615726665) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((889615726665 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-209895901111 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G020082P07LogDown - (1 : Rat)) = N3.frac (-209895901111) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((889615726665 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1989127354441 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G020082P07LogDown + (1 : Rat)) = N3.frac (1989127354441) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-209895901111 : Int) * 1099511627776 * (1989127354441 : Int) = (-209895901111 : Int) * 1099511627776 * (1989127354441 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G020082P07LogDown - (1 : Rat)) / (q11EdgeS003G020082P07LogDown + (1 : Rat))) = N3.frac (-209895901111) (1989127354441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G020082P07LogDown = ((q11EdgeS003G020082P07LogDown - (1 : Rat)) / (q11EdgeS003G020082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G020082P07LogDown = N3.frac (-209895901111) (1989127354441) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G020082P07LogY = N3.frac (-209895901111) (1989127354441) := rfl
  have hInt23 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-209895901111 : Int) * 1989127354441 = (-209895901111 : Int) * 1989127354441 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G020082P07LogDown = q11EdgeS003G020082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G020082P07LogH0 : Rat := ((3372476228288479770944985234040970038474199319887358747475486515427672963353438780318415025270192007047811468313013538157512748 : Rat) / 3359921550715358607354146464815586331360786052178155914501635434494683170929840314069297383636021674621836213170147203917629465)
def q11EdgeS003G020082P07LogH1 : Rat := ((284969019672059302156310029041535513999851388474893503121472281024581142173124816797362402018731605923 : Rat) / 849188213564463945093027664447488804337078645245074818987329837709338835434404055928187529687533912265)
def q11EdgeS003G020082P07LogH2 : Rat := ((43269232325010681728042027676289155799460682040176058457559178122391546208608 : Rat) / 214624243802142441939109765668799811198075224679010574199092179011285156371065)
def q11EdgeS003G020082P07LogH3 : Rat := ((1563379803560485042555035582776234754303058099717199 : Rat) / 10848847238303003351488514307228955569872723277385173)
def q11EdgeS003G020082P07LogH4 : Rat := ((43919410557768756285956180 : Rat) / 391706135586359712599825619)
def q11EdgeS003G020082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082P07LogP1 : Rat := ((44056289303198691034321 : Rat) / 3956627632185451642422481)
def q11EdgeS003G020082P07LogP2 : Rat := ((1940956627167139405188956034463645548799931041 : Rat) / 15654902219773453609651535796867179754506094195361)
def q11EdgeS003G020082P07LogP3 : Rat := ((85511346691436253649760024931437797122911742665309340401829764258161 : Rat) / 61940618701917010660637739009754635266399776242138693852551855414512310641)
def q11EdgeS003G020082P07LogP4 : Rat := ((3767312628544037801296620385374624460423086907618781694848485262883692024373200606355343681 : Rat) / 245075963510667805221653005612550881482562379580108172867916259079174267080636091176966098033920321)
def q11EdgeS003G020082P07LogP5 : Rat := ((165973815058730036292467916353269153442671568337473090851587980603051290800801939513091971200318911945043321475601 : Rat) / 969674329210781704864111533857312072542795397454013250938422924818090381220733135373534598451954307250169181290085773136401)
def q11EdgeS003G020082P07LogP6 : Rat := ((7312190412983005923660877478976890892258175798415677698425634473210386890639064737890112328985913273391603116296528491249243474655101921 : Rat) / 3836640245176271342752469511539653627747684594584026861404956194025572520379039882918786200490373666859909174444267264770968312462033782940881830881)
theorem q11EdgeS003G020082P07LogH6_exact : hsum (q11EdgeS003G020082P07LogY ^ 2) 6 0 = q11EdgeS003G020082P07LogH6 := by
  have hBridge1 : q11EdgeS003G020082P07LogY = N3.frac (-209895901111) (1989127354441) := rfl
  have hInt2 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-209895901111 : Int) * (-209895901111 : Int) * (3956627632185451642422481 : Int) = (44056289303198691034321 : Int) * 1989127354441 * 1989127354441 := rfl
  have hBridge6 : (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) = N3.frac (44056289303198691034321) (3956627632185451642422481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P07LogY ^ 2) = (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) := pow_two q11EdgeS003G020082P07LogY
  have hBridge8 : (q11EdgeS003G020082P07LogY ^ 2) = N3.frac (44056289303198691034321) (3956627632185451642422481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G020082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G020082P07LogH5_exact : hsum (q11EdgeS003G020082P07LogY ^ 2) 5 1 = q11EdgeS003G020082P07LogH5 := by
  have hBridge1 : q11EdgeS003G020082P07LogY = N3.frac (-209895901111) (1989127354441) := rfl
  have hInt2 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-209895901111 : Int) * (-209895901111 : Int) * (3956627632185451642422481 : Int) = (44056289303198691034321 : Int) * 1989127354441 * 1989127354441 := rfl
  have hBridge6 : (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) = N3.frac (44056289303198691034321) (3956627632185451642422481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P07LogY ^ 2) = (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) := pow_two q11EdgeS003G020082P07LogY
  have hBridge8 : (q11EdgeS003G020082P07LogY ^ 2) = N3.frac (44056289303198691034321) (3956627632185451642422481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44056289303198691034321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3956627632185451642422481 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G020082P07LogY ^ 2) * q11EdgeS003G020082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082P07LogY ^ 2) * q11EdgeS003G020082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082P07LogY ^ 2) * q11EdgeS003G020082P07LogH6)) = q11EdgeS003G020082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P07LogY ^ 2) 5 0 q11EdgeS003G020082P07LogH6 q11EdgeS003G020082P07LogH5 q11EdgeS003G020082P07LogH6_exact hBridge32
theorem q11EdgeS003G020082P07LogH4_exact : hsum (q11EdgeS003G020082P07LogY ^ 2) 4 2 = q11EdgeS003G020082P07LogH4 := by
  have hBridge1 : q11EdgeS003G020082P07LogY = N3.frac (-209895901111) (1989127354441) := rfl
  have hInt2 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-209895901111 : Int) * (-209895901111 : Int) * (3956627632185451642422481 : Int) = (44056289303198691034321 : Int) * 1989127354441 * 1989127354441 := rfl
  have hBridge6 : (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) = N3.frac (44056289303198691034321) (3956627632185451642422481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P07LogY ^ 2) = (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) := pow_two q11EdgeS003G020082P07LogY
  have hBridge8 : (q11EdgeS003G020082P07LogY ^ 2) = N3.frac (44056289303198691034321) (3956627632185451642422481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P07LogH4 = N3.frac (43919410557768756285956180) (391706135586359712599825619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43522903954039968066647291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44056289303198691034321 : Int) * (1 : Int) * (43522903954039968066647291 : Int) = (44056289303198691034321 : Int) * 3956627632185451642422481 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G020082P07LogY ^ 2) * q11EdgeS003G020082P07LogH5) = N3.frac (44056289303198691034321) (43522903954039968066647291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43522903954039968066647291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (391706135586359712599825619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43522903954039968066647291 + (44056289303198691034321 : Int) * 9) * (391706135586359712599825619 : Int) = (43919410557768756285956180 : Int) * 9 * 43522903954039968066647291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082P07LogY ^ 2) * q11EdgeS003G020082P07LogH5)) = N3.frac (43919410557768756285956180) (391706135586359712599825619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (391706135586359712599825619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (391706135586359712599825619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43919410557768756285956180 : Int) * 391706135586359712599825619 = (43919410557768756285956180 : Int) * 391706135586359712599825619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082P07LogY ^ 2) * q11EdgeS003G020082P07LogH5)) = q11EdgeS003G020082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P07LogY ^ 2) 4 1 q11EdgeS003G020082P07LogH5 q11EdgeS003G020082P07LogH4 q11EdgeS003G020082P07LogH5_exact hBridge32
theorem q11EdgeS003G020082P07LogH3_exact : hsum (q11EdgeS003G020082P07LogY ^ 2) 3 3 = q11EdgeS003G020082P07LogH3 := by
  have hBridge1 : q11EdgeS003G020082P07LogY = N3.frac (-209895901111) (1989127354441) := rfl
  have hInt2 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-209895901111 : Int) * (-209895901111 : Int) * (3956627632185451642422481 : Int) = (44056289303198691034321 : Int) * 1989127354441 * 1989127354441 := rfl
  have hBridge6 : (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) = N3.frac (44056289303198691034321) (3956627632185451642422481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P07LogY ^ 2) = (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) := pow_two q11EdgeS003G020082P07LogY
  have hBridge8 : (q11EdgeS003G020082P07LogY ^ 2) = N3.frac (44056289303198691034321) (3956627632185451642422481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P07LogH3 = N3.frac (1563379803560485042555035582776234754303058099717199) (10848847238303003351488514307228955569872723277385173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P07LogH4 = N3.frac (43919410557768756285956180) (391706135586359712599825619) := rfl
  have hInt19 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (391706135586359712599825619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1549835319757571907355502043889850795696103325340739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44056289303198691034321 : Int) * (43919410557768756285956180 : Int) * (1549835319757571907355502043889850795696103325340739 : Int) = (1934926257559019314219076983769136943850682053780 : Int) * 3956627632185451642422481 * 391706135586359712599825619 := rfl
  have hBridge23 : ((q11EdgeS003G020082P07LogY ^ 2) * q11EdgeS003G020082P07LogH4) = N3.frac (1934926257559019314219076983769136943850682053780) (1549835319757571907355502043889850795696103325340739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1549835319757571907355502043889850795696103325340739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10848847238303003351488514307228955569872723277385173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1549835319757571907355502043889850795696103325340739 + (1934926257559019314219076983769136943850682053780 : Int) * 7) * (10848847238303003351488514307228955569872723277385173 : Int) = (1563379803560485042555035582776234754303058099717199 : Int) * 7 * 1549835319757571907355502043889850795696103325340739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082P07LogY ^ 2) * q11EdgeS003G020082P07LogH4)) = N3.frac (1563379803560485042555035582776234754303058099717199) (10848847238303003351488514307228955569872723277385173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10848847238303003351488514307228955569872723277385173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10848847238303003351488514307228955569872723277385173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1563379803560485042555035582776234754303058099717199 : Int) * 10848847238303003351488514307228955569872723277385173 = (1563379803560485042555035582776234754303058099717199 : Int) * 10848847238303003351488514307228955569872723277385173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082P07LogY ^ 2) * q11EdgeS003G020082P07LogH4)) = q11EdgeS003G020082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P07LogY ^ 2) 3 2 q11EdgeS003G020082P07LogH4 q11EdgeS003G020082P07LogH3 q11EdgeS003G020082P07LogH4_exact hBridge32
theorem q11EdgeS003G020082P07LogH2_exact : hsum (q11EdgeS003G020082P07LogY ^ 2) 2 4 = q11EdgeS003G020082P07LogH2 := by
  have hBridge1 : q11EdgeS003G020082P07LogY = N3.frac (-209895901111) (1989127354441) := rfl
  have hInt2 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-209895901111 : Int) * (-209895901111 : Int) * (3956627632185451642422481 : Int) = (44056289303198691034321 : Int) * 1989127354441 * 1989127354441 := rfl
  have hBridge6 : (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) = N3.frac (44056289303198691034321) (3956627632185451642422481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P07LogY ^ 2) = (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) := pow_two q11EdgeS003G020082P07LogY
  have hBridge8 : (q11EdgeS003G020082P07LogY ^ 2) = N3.frac (44056289303198691034321) (3956627632185451642422481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P07LogH2 = N3.frac (43269232325010681728042027676289155799460682040176058457559178122391546208608) (214624243802142441939109765668799811198075224679010574199092179011285156371065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P07LogH3 = N3.frac (1563379803560485042555035582776234754303058099717199) (10848847238303003351488514307228955569872723277385173) := rfl
  have hInt19 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10848847238303003351488514307228955569872723277385173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42924848760428488387821953133759962239615044935802114839818435802257031274213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44056289303198691034321 : Int) * (1563379803560485042555035582776234754303058099717199 : Int) * (42924848760428488387821953133759962239615044935802114839818435802257031274213 : Int) = (68876712916438668044014908505838711969127420874788723548148464026902986879 : Int) * 3956627632185451642422481 * 10848847238303003351488514307228955569872723277385173 := rfl
  have hBridge23 : ((q11EdgeS003G020082P07LogY ^ 2) * q11EdgeS003G020082P07LogH3) = N3.frac (68876712916438668044014908505838711969127420874788723548148464026902986879) (42924848760428488387821953133759962239615044935802114839818435802257031274213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42924848760428488387821953133759962239615044935802114839818435802257031274213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (214624243802142441939109765668799811198075224679010574199092179011285156371065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42924848760428488387821953133759962239615044935802114839818435802257031274213 + (68876712916438668044014908505838711969127420874788723548148464026902986879 : Int) * 5) * (214624243802142441939109765668799811198075224679010574199092179011285156371065 : Int) = (43269232325010681728042027676289155799460682040176058457559178122391546208608 : Int) * 5 * 42924848760428488387821953133759962239615044935802114839818435802257031274213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082P07LogY ^ 2) * q11EdgeS003G020082P07LogH3)) = N3.frac (43269232325010681728042027676289155799460682040176058457559178122391546208608) (214624243802142441939109765668799811198075224679010574199092179011285156371065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (214624243802142441939109765668799811198075224679010574199092179011285156371065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (214624243802142441939109765668799811198075224679010574199092179011285156371065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43269232325010681728042027676289155799460682040176058457559178122391546208608 : Int) * 214624243802142441939109765668799811198075224679010574199092179011285156371065 = (43269232325010681728042027676289155799460682040176058457559178122391546208608 : Int) * 214624243802142441939109765668799811198075224679010574199092179011285156371065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082P07LogY ^ 2) * q11EdgeS003G020082P07LogH3)) = q11EdgeS003G020082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P07LogY ^ 2) 2 3 q11EdgeS003G020082P07LogH3 q11EdgeS003G020082P07LogH2 q11EdgeS003G020082P07LogH3_exact hBridge32
theorem q11EdgeS003G020082P07LogH1_exact : hsum (q11EdgeS003G020082P07LogY ^ 2) 1 5 = q11EdgeS003G020082P07LogH1 := by
  have hBridge1 : q11EdgeS003G020082P07LogY = N3.frac (-209895901111) (1989127354441) := rfl
  have hInt2 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-209895901111 : Int) * (-209895901111 : Int) * (3956627632185451642422481 : Int) = (44056289303198691034321 : Int) * 1989127354441 * 1989127354441 := rfl
  have hBridge6 : (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) = N3.frac (44056289303198691034321) (3956627632185451642422481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P07LogY ^ 2) = (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) := pow_two q11EdgeS003G020082P07LogY
  have hBridge8 : (q11EdgeS003G020082P07LogY ^ 2) = N3.frac (44056289303198691034321) (3956627632185451642422481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P07LogH1 = N3.frac (284969019672059302156310029041535513999851388474893503121472281024581142173124816797362402018731605923) (849188213564463945093027664447488804337078645245074818987329837709338835434404055928187529687533912265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P07LogH2 = N3.frac (43269232325010681728042027676289155799460682040176058457559178122391546208608) (214624243802142441939109765668799811198075224679010574199092179011285156371065) := rfl
  have hInt19 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (214624243802142441939109765668799811198075224679010574199092179011285156371065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (849188213564463945093027664447488804337078645245074818987329837709338835434404055928187529687533912265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44056289303198691034321 : Int) * (43269232325010681728042027676289155799460682040176058457559178122391546208608 : Int) * (849188213564463945093027664447488804337078645245074818987329837709338835434404055928187529687533912265 : Int) = (1906281817237987125300807559039245887491840059868563459029001788134863694990131487966558789553635168 : Int) * 3956627632185451642422481 * 214624243802142441939109765668799811198075224679010574199092179011285156371065 := rfl
  have hBridge23 : ((q11EdgeS003G020082P07LogY ^ 2) * q11EdgeS003G020082P07LogH2) = N3.frac (1906281817237987125300807559039245887491840059868563459029001788134863694990131487966558789553635168) (849188213564463945093027664447488804337078645245074818987329837709338835434404055928187529687533912265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (849188213564463945093027664447488804337078645245074818987329837709338835434404055928187529687533912265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (849188213564463945093027664447488804337078645245074818987329837709338835434404055928187529687533912265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 849188213564463945093027664447488804337078645245074818987329837709338835434404055928187529687533912265 + (1906281817237987125300807559039245887491840059868563459029001788134863694990131487966558789553635168 : Int) * 3) * (849188213564463945093027664447488804337078645245074818987329837709338835434404055928187529687533912265 : Int) = (284969019672059302156310029041535513999851388474893503121472281024581142173124816797362402018731605923 : Int) * 3 * 849188213564463945093027664447488804337078645245074818987329837709338835434404055928187529687533912265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082P07LogY ^ 2) * q11EdgeS003G020082P07LogH2)) = N3.frac (284969019672059302156310029041535513999851388474893503121472281024581142173124816797362402018731605923) (849188213564463945093027664447488804337078645245074818987329837709338835434404055928187529687533912265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (849188213564463945093027664447488804337078645245074818987329837709338835434404055928187529687533912265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (849188213564463945093027664447488804337078645245074818987329837709338835434404055928187529687533912265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (284969019672059302156310029041535513999851388474893503121472281024581142173124816797362402018731605923 : Int) * 849188213564463945093027664447488804337078645245074818987329837709338835434404055928187529687533912265 = (284969019672059302156310029041535513999851388474893503121472281024581142173124816797362402018731605923 : Int) * 849188213564463945093027664447488804337078645245074818987329837709338835434404055928187529687533912265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082P07LogY ^ 2) * q11EdgeS003G020082P07LogH2)) = q11EdgeS003G020082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P07LogY ^ 2) 1 4 q11EdgeS003G020082P07LogH2 q11EdgeS003G020082P07LogH1 q11EdgeS003G020082P07LogH2_exact hBridge32
theorem q11EdgeS003G020082P07LogH0_exact : hsum (q11EdgeS003G020082P07LogY ^ 2) 0 6 = q11EdgeS003G020082P07LogH0 := by
  have hBridge1 : q11EdgeS003G020082P07LogY = N3.frac (-209895901111) (1989127354441) := rfl
  have hInt2 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-209895901111 : Int) * (-209895901111 : Int) * (3956627632185451642422481 : Int) = (44056289303198691034321 : Int) * 1989127354441 * 1989127354441 := rfl
  have hBridge6 : (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) = N3.frac (44056289303198691034321) (3956627632185451642422481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P07LogY ^ 2) = (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) := pow_two q11EdgeS003G020082P07LogY
  have hBridge8 : (q11EdgeS003G020082P07LogY ^ 2) = N3.frac (44056289303198691034321) (3956627632185451642422481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P07LogH0 = N3.frac (3372476228288479770944985234040970038474199319887358747475486515427672963353438780318415025270192007047811468313013538157512748) (3359921550715358607354146464815586331360786052178155914501635434494683170929840314069297383636021674621836213170147203917629465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P07LogH1 = N3.frac (284969019672059302156310029041535513999851388474893503121472281024581142173124816797362402018731605923) (849188213564463945093027664447488804337078645245074818987329837709338835434404055928187529687533912265) := rfl
  have hInt19 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (849188213564463945093027664447488804337078645245074818987329837709338835434404055928187529687533912265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3359921550715358607354146464815586331360786052178155914501635434494683170929840314069297383636021674621836213170147203917629465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44056289303198691034321 : Int) * (284969019672059302156310029041535513999851388474893503121472281024581142173124816797362402018731605923 : Int) * (3359921550715358607354146464815586331360786052178155914501635434494683170929840314069297383636021674621836213170147203917629465 : Int) = (12554677573121163590838769225383707113413267709202832973851080932989792423598466249117641634170332425975255142866334239883283 : Int) * 3956627632185451642422481 * 849188213564463945093027664447488804337078645245074818987329837709338835434404055928187529687533912265 := rfl
  have hBridge23 : ((q11EdgeS003G020082P07LogY ^ 2) * q11EdgeS003G020082P07LogH1) = N3.frac (12554677573121163590838769225383707113413267709202832973851080932989792423598466249117641634170332425975255142866334239883283) (3359921550715358607354146464815586331360786052178155914501635434494683170929840314069297383636021674621836213170147203917629465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3359921550715358607354146464815586331360786052178155914501635434494683170929840314069297383636021674621836213170147203917629465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3359921550715358607354146464815586331360786052178155914501635434494683170929840314069297383636021674621836213170147203917629465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3359921550715358607354146464815586331360786052178155914501635434494683170929840314069297383636021674621836213170147203917629465 + (12554677573121163590838769225383707113413267709202832973851080932989792423598466249117641634170332425975255142866334239883283 : Int) * 1) * (3359921550715358607354146464815586331360786052178155914501635434494683170929840314069297383636021674621836213170147203917629465 : Int) = (3372476228288479770944985234040970038474199319887358747475486515427672963353438780318415025270192007047811468313013538157512748 : Int) * 1 * 3359921550715358607354146464815586331360786052178155914501635434494683170929840314069297383636021674621836213170147203917629465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082P07LogY ^ 2) * q11EdgeS003G020082P07LogH1)) = N3.frac (3372476228288479770944985234040970038474199319887358747475486515427672963353438780318415025270192007047811468313013538157512748) (3359921550715358607354146464815586331360786052178155914501635434494683170929840314069297383636021674621836213170147203917629465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3359921550715358607354146464815586331360786052178155914501635434494683170929840314069297383636021674621836213170147203917629465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3359921550715358607354146464815586331360786052178155914501635434494683170929840314069297383636021674621836213170147203917629465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3372476228288479770944985234040970038474199319887358747475486515427672963353438780318415025270192007047811468313013538157512748 : Int) * 3359921550715358607354146464815586331360786052178155914501635434494683170929840314069297383636021674621836213170147203917629465 = (3372476228288479770944985234040970038474199319887358747475486515427672963353438780318415025270192007047811468313013538157512748 : Int) * 3359921550715358607354146464815586331360786052178155914501635434494683170929840314069297383636021674621836213170147203917629465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082P07LogY ^ 2) * q11EdgeS003G020082P07LogH1)) = q11EdgeS003G020082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P07LogY ^ 2) 0 5 q11EdgeS003G020082P07LogH1 q11EdgeS003G020082P07LogH0 q11EdgeS003G020082P07LogH1_exact hBridge32
theorem q11EdgeS003G020082P07LogP0_exact : (q11EdgeS003G020082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G020082P07LogP0 := by
  have hBridge1 : q11EdgeS003G020082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G020082P07LogP1_exact : (q11EdgeS003G020082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G020082P07LogP1 := by
  have hBridge1 : q11EdgeS003G020082P07LogP1 = N3.frac (44056289303198691034321) (3956627632185451642422481) := rfl
  have hBridge2 : q11EdgeS003G020082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082P07LogY = N3.frac (-209895901111) (1989127354441) := rfl
  have hInt4 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-209895901111 : Int) * (-209895901111 : Int) * (3956627632185451642422481 : Int) = (44056289303198691034321 : Int) * 1989127354441 * 1989127354441 := rfl
  have hBridge8 : (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) = N3.frac (44056289303198691034321) (3956627632185451642422481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P07LogY ^ 2) = (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) := pow_two q11EdgeS003G020082P07LogY
  have hBridge10 : (q11EdgeS003G020082P07LogY ^ 2) = N3.frac (44056289303198691034321) (3956627632185451642422481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (44056289303198691034321 : Int) * (3956627632185451642422481 : Int) = (44056289303198691034321 : Int) * 1 * 3956627632185451642422481 := rfl
  have hBridge15 : (q11EdgeS003G020082P07LogP0 * (q11EdgeS003G020082P07LogY ^ 2)) = N3.frac (44056289303198691034321) (3956627632185451642422481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44056289303198691034321 : Int) * 3956627632185451642422481 = (44056289303198691034321 : Int) * 3956627632185451642422481 := rfl
  have hBridge19 : (q11EdgeS003G020082P07LogP0 * (q11EdgeS003G020082P07LogY ^ 2)) = q11EdgeS003G020082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P07LogY ^ 2) 0 q11EdgeS003G020082P07LogP0 q11EdgeS003G020082P07LogP1 q11EdgeS003G020082P07LogP0_exact hBridge19
theorem q11EdgeS003G020082P07LogP2_exact : (q11EdgeS003G020082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G020082P07LogP2 := by
  have hBridge1 : q11EdgeS003G020082P07LogP2 = N3.frac (1940956627167139405188956034463645548799931041) (15654902219773453609651535796867179754506094195361) := rfl
  have hBridge2 : q11EdgeS003G020082P07LogP1 = N3.frac (44056289303198691034321) (3956627632185451642422481) := rfl
  have hBridge3 : q11EdgeS003G020082P07LogY = N3.frac (-209895901111) (1989127354441) := rfl
  have hInt4 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-209895901111 : Int) * (-209895901111 : Int) * (3956627632185451642422481 : Int) = (44056289303198691034321 : Int) * 1989127354441 * 1989127354441 := rfl
  have hBridge8 : (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) = N3.frac (44056289303198691034321) (3956627632185451642422481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P07LogY ^ 2) = (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) := pow_two q11EdgeS003G020082P07LogY
  have hBridge10 : (q11EdgeS003G020082P07LogY ^ 2) = N3.frac (44056289303198691034321) (3956627632185451642422481) := hBridge9.trans hBridge8
  have hInt11 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15654902219773453609651535796867179754506094195361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44056289303198691034321 : Int) * (44056289303198691034321 : Int) * (15654902219773453609651535796867179754506094195361 : Int) = (1940956627167139405188956034463645548799931041 : Int) * 3956627632185451642422481 * 3956627632185451642422481 := rfl
  have hBridge15 : (q11EdgeS003G020082P07LogP1 * (q11EdgeS003G020082P07LogY ^ 2)) = N3.frac (1940956627167139405188956034463645548799931041) (15654902219773453609651535796867179754506094195361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15654902219773453609651535796867179754506094195361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15654902219773453609651535796867179754506094195361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1940956627167139405188956034463645548799931041 : Int) * 15654902219773453609651535796867179754506094195361 = (1940956627167139405188956034463645548799931041 : Int) * 15654902219773453609651535796867179754506094195361 := rfl
  have hBridge19 : (q11EdgeS003G020082P07LogP1 * (q11EdgeS003G020082P07LogY ^ 2)) = q11EdgeS003G020082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P07LogY ^ 2) 1 q11EdgeS003G020082P07LogP1 q11EdgeS003G020082P07LogP2 q11EdgeS003G020082P07LogP1_exact hBridge19
theorem q11EdgeS003G020082P07LogP3_exact : (q11EdgeS003G020082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G020082P07LogP3 := by
  have hBridge1 : q11EdgeS003G020082P07LogP3 = N3.frac (85511346691436253649760024931437797122911742665309340401829764258161) (61940618701917010660637739009754635266399776242138693852551855414512310641) := rfl
  have hBridge2 : q11EdgeS003G020082P07LogP2 = N3.frac (1940956627167139405188956034463645548799931041) (15654902219773453609651535796867179754506094195361) := rfl
  have hBridge3 : q11EdgeS003G020082P07LogY = N3.frac (-209895901111) (1989127354441) := rfl
  have hInt4 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-209895901111 : Int) * (-209895901111 : Int) * (3956627632185451642422481 : Int) = (44056289303198691034321 : Int) * 1989127354441 * 1989127354441 := rfl
  have hBridge8 : (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) = N3.frac (44056289303198691034321) (3956627632185451642422481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P07LogY ^ 2) = (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) := pow_two q11EdgeS003G020082P07LogY
  have hBridge10 : (q11EdgeS003G020082P07LogY ^ 2) = N3.frac (44056289303198691034321) (3956627632185451642422481) := hBridge9.trans hBridge8
  have hInt11 : (15654902219773453609651535796867179754506094195361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (61940618701917010660637739009754635266399776242138693852551855414512310641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1940956627167139405188956034463645548799931041 : Int) * (44056289303198691034321 : Int) * (61940618701917010660637739009754635266399776242138693852551855414512310641 : Int) = (85511346691436253649760024931437797122911742665309340401829764258161 : Int) * 15654902219773453609651535796867179754506094195361 * 3956627632185451642422481 := rfl
  have hBridge15 : (q11EdgeS003G020082P07LogP2 * (q11EdgeS003G020082P07LogY ^ 2)) = N3.frac (85511346691436253649760024931437797122911742665309340401829764258161) (61940618701917010660637739009754635266399776242138693852551855414512310641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61940618701917010660637739009754635266399776242138693852551855414512310641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (61940618701917010660637739009754635266399776242138693852551855414512310641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85511346691436253649760024931437797122911742665309340401829764258161 : Int) * 61940618701917010660637739009754635266399776242138693852551855414512310641 = (85511346691436253649760024931437797122911742665309340401829764258161 : Int) * 61940618701917010660637739009754635266399776242138693852551855414512310641 := rfl
  have hBridge19 : (q11EdgeS003G020082P07LogP2 * (q11EdgeS003G020082P07LogY ^ 2)) = q11EdgeS003G020082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P07LogY ^ 2) 2 q11EdgeS003G020082P07LogP2 q11EdgeS003G020082P07LogP3 q11EdgeS003G020082P07LogP2_exact hBridge19
theorem q11EdgeS003G020082P07LogP4_exact : (q11EdgeS003G020082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G020082P07LogP4 := by
  have hBridge1 : q11EdgeS003G020082P07LogP4 = N3.frac (3767312628544037801296620385374624460423086907618781694848485262883692024373200606355343681) (245075963510667805221653005612550881482562379580108172867916259079174267080636091176966098033920321) := rfl
  have hBridge2 : q11EdgeS003G020082P07LogP3 = N3.frac (85511346691436253649760024931437797122911742665309340401829764258161) (61940618701917010660637739009754635266399776242138693852551855414512310641) := rfl
  have hBridge3 : q11EdgeS003G020082P07LogY = N3.frac (-209895901111) (1989127354441) := rfl
  have hInt4 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-209895901111 : Int) * (-209895901111 : Int) * (3956627632185451642422481 : Int) = (44056289303198691034321 : Int) * 1989127354441 * 1989127354441 := rfl
  have hBridge8 : (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) = N3.frac (44056289303198691034321) (3956627632185451642422481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P07LogY ^ 2) = (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) := pow_two q11EdgeS003G020082P07LogY
  have hBridge10 : (q11EdgeS003G020082P07LogY ^ 2) = N3.frac (44056289303198691034321) (3956627632185451642422481) := hBridge9.trans hBridge8
  have hInt11 : (61940618701917010660637739009754635266399776242138693852551855414512310641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (245075963510667805221653005612550881482562379580108172867916259079174267080636091176966098033920321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85511346691436253649760024931437797122911742665309340401829764258161 : Int) * (44056289303198691034321 : Int) * (245075963510667805221653005612550881482562379580108172867916259079174267080636091176966098033920321 : Int) = (3767312628544037801296620385374624460423086907618781694848485262883692024373200606355343681 : Int) * 61940618701917010660637739009754635266399776242138693852551855414512310641 * 3956627632185451642422481 := rfl
  have hBridge15 : (q11EdgeS003G020082P07LogP3 * (q11EdgeS003G020082P07LogY ^ 2)) = N3.frac (3767312628544037801296620385374624460423086907618781694848485262883692024373200606355343681) (245075963510667805221653005612550881482562379580108172867916259079174267080636091176966098033920321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (245075963510667805221653005612550881482562379580108172867916259079174267080636091176966098033920321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (245075963510667805221653005612550881482562379580108172867916259079174267080636091176966098033920321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3767312628544037801296620385374624460423086907618781694848485262883692024373200606355343681 : Int) * 245075963510667805221653005612550881482562379580108172867916259079174267080636091176966098033920321 = (3767312628544037801296620385374624460423086907618781694848485262883692024373200606355343681 : Int) * 245075963510667805221653005612550881482562379580108172867916259079174267080636091176966098033920321 := rfl
  have hBridge19 : (q11EdgeS003G020082P07LogP3 * (q11EdgeS003G020082P07LogY ^ 2)) = q11EdgeS003G020082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P07LogY ^ 2) 3 q11EdgeS003G020082P07LogP3 q11EdgeS003G020082P07LogP4 q11EdgeS003G020082P07LogP3_exact hBridge19
theorem q11EdgeS003G020082P07LogP5_exact : (q11EdgeS003G020082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G020082P07LogP5 := by
  have hBridge1 : q11EdgeS003G020082P07LogP5 = N3.frac (165973815058730036292467916353269153442671568337473090851587980603051290800801939513091971200318911945043321475601) (969674329210781704864111533857312072542795397454013250938422924818090381220733135373534598451954307250169181290085773136401) := rfl
  have hBridge2 : q11EdgeS003G020082P07LogP4 = N3.frac (3767312628544037801296620385374624460423086907618781694848485262883692024373200606355343681) (245075963510667805221653005612550881482562379580108172867916259079174267080636091176966098033920321) := rfl
  have hBridge3 : q11EdgeS003G020082P07LogY = N3.frac (-209895901111) (1989127354441) := rfl
  have hInt4 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-209895901111 : Int) * (-209895901111 : Int) * (3956627632185451642422481 : Int) = (44056289303198691034321 : Int) * 1989127354441 * 1989127354441 := rfl
  have hBridge8 : (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) = N3.frac (44056289303198691034321) (3956627632185451642422481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P07LogY ^ 2) = (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) := pow_two q11EdgeS003G020082P07LogY
  have hBridge10 : (q11EdgeS003G020082P07LogY ^ 2) = N3.frac (44056289303198691034321) (3956627632185451642422481) := hBridge9.trans hBridge8
  have hInt11 : (245075963510667805221653005612550881482562379580108172867916259079174267080636091176966098033920321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (969674329210781704864111533857312072542795397454013250938422924818090381220733135373534598451954307250169181290085773136401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3767312628544037801296620385374624460423086907618781694848485262883692024373200606355343681 : Int) * (44056289303198691034321 : Int) * (969674329210781704864111533857312072542795397454013250938422924818090381220733135373534598451954307250169181290085773136401 : Int) = (165973815058730036292467916353269153442671568337473090851587980603051290800801939513091971200318911945043321475601 : Int) * 245075963510667805221653005612550881482562379580108172867916259079174267080636091176966098033920321 * 3956627632185451642422481 := rfl
  have hBridge15 : (q11EdgeS003G020082P07LogP4 * (q11EdgeS003G020082P07LogY ^ 2)) = N3.frac (165973815058730036292467916353269153442671568337473090851587980603051290800801939513091971200318911945043321475601) (969674329210781704864111533857312072542795397454013250938422924818090381220733135373534598451954307250169181290085773136401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (969674329210781704864111533857312072542795397454013250938422924818090381220733135373534598451954307250169181290085773136401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (969674329210781704864111533857312072542795397454013250938422924818090381220733135373534598451954307250169181290085773136401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (165973815058730036292467916353269153442671568337473090851587980603051290800801939513091971200318911945043321475601 : Int) * 969674329210781704864111533857312072542795397454013250938422924818090381220733135373534598451954307250169181290085773136401 = (165973815058730036292467916353269153442671568337473090851587980603051290800801939513091971200318911945043321475601 : Int) * 969674329210781704864111533857312072542795397454013250938422924818090381220733135373534598451954307250169181290085773136401 := rfl
  have hBridge19 : (q11EdgeS003G020082P07LogP4 * (q11EdgeS003G020082P07LogY ^ 2)) = q11EdgeS003G020082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P07LogY ^ 2) 4 q11EdgeS003G020082P07LogP4 q11EdgeS003G020082P07LogP5 q11EdgeS003G020082P07LogP4_exact hBridge19
theorem q11EdgeS003G020082P07LogP6_exact : (q11EdgeS003G020082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G020082P07LogP6 := by
  have hBridge1 : q11EdgeS003G020082P07LogP6 = N3.frac (7312190412983005923660877478976890892258175798415677698425634473210386890639064737890112328985913273391603116296528491249243474655101921) (3836640245176271342752469511539653627747684594584026861404956194025572520379039882918786200490373666859909174444267264770968312462033782940881830881) := rfl
  have hBridge2 : q11EdgeS003G020082P07LogP5 = N3.frac (165973815058730036292467916353269153442671568337473090851587980603051290800801939513091971200318911945043321475601) (969674329210781704864111533857312072542795397454013250938422924818090381220733135373534598451954307250169181290085773136401) := rfl
  have hBridge3 : q11EdgeS003G020082P07LogY = N3.frac (-209895901111) (1989127354441) := rfl
  have hInt4 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-209895901111 : Int) * (-209895901111 : Int) * (3956627632185451642422481 : Int) = (44056289303198691034321 : Int) * 1989127354441 * 1989127354441 := rfl
  have hBridge8 : (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) = N3.frac (44056289303198691034321) (3956627632185451642422481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P07LogY ^ 2) = (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) := pow_two q11EdgeS003G020082P07LogY
  have hBridge10 : (q11EdgeS003G020082P07LogY ^ 2) = N3.frac (44056289303198691034321) (3956627632185451642422481) := hBridge9.trans hBridge8
  have hInt11 : (969674329210781704864111533857312072542795397454013250938422924818090381220733135373534598451954307250169181290085773136401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3836640245176271342752469511539653627747684594584026861404956194025572520379039882918786200490373666859909174444267264770968312462033782940881830881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (165973815058730036292467916353269153442671568337473090851587980603051290800801939513091971200318911945043321475601 : Int) * (44056289303198691034321 : Int) * (3836640245176271342752469511539653627747684594584026861404956194025572520379039882918786200490373666859909174444267264770968312462033782940881830881 : Int) = (7312190412983005923660877478976890892258175798415677698425634473210386890639064737890112328985913273391603116296528491249243474655101921 : Int) * 969674329210781704864111533857312072542795397454013250938422924818090381220733135373534598451954307250169181290085773136401 * 3956627632185451642422481 := rfl
  have hBridge15 : (q11EdgeS003G020082P07LogP5 * (q11EdgeS003G020082P07LogY ^ 2)) = N3.frac (7312190412983005923660877478976890892258175798415677698425634473210386890639064737890112328985913273391603116296528491249243474655101921) (3836640245176271342752469511539653627747684594584026861404956194025572520379039882918786200490373666859909174444267264770968312462033782940881830881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3836640245176271342752469511539653627747684594584026861404956194025572520379039882918786200490373666859909174444267264770968312462033782940881830881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3836640245176271342752469511539653627747684594584026861404956194025572520379039882918786200490373666859909174444267264770968312462033782940881830881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7312190412983005923660877478976890892258175798415677698425634473210386890639064737890112328985913273391603116296528491249243474655101921 : Int) * 3836640245176271342752469511539653627747684594584026861404956194025572520379039882918786200490373666859909174444267264770968312462033782940881830881 = (7312190412983005923660877478976890892258175798415677698425634473210386890639064737890112328985913273391603116296528491249243474655101921 : Int) * 3836640245176271342752469511539653627747684594584026861404956194025572520379039882918786200490373666859909174444267264770968312462033782940881830881 := rfl
  have hBridge19 : (q11EdgeS003G020082P07LogP5 * (q11EdgeS003G020082P07LogY ^ 2)) = q11EdgeS003G020082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P07LogY ^ 2) 5 q11EdgeS003G020082P07LogP5 q11EdgeS003G020082P07LogP6 q11EdgeS003G020082P07LogP5_exact hBridge19
def q11EdgeS003G020082P07LogPositive : QI := ⟨((529211875413 : Rat) / 1099511627776), ((66151484427 : Rat) / 137438953472)⟩
theorem q11EdgeS003G020082P07LogPositive_exact : logPos q11EdgeS003G020082P07LogArgument q11EdgeS003G020082P07LogK = q11EdgeS003G020082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G020082P07LogArgument q11EdgeS003G020082P07LogK q11EdgeS003G020082P07LogDown q11EdgeS003G020082P07LogUp q11EdgeS003G020082P07LogY q11EdgeS003G020082P07LogH0 q11EdgeS003G020082P07LogP6 q11EdgeS003G020082P07LogPositive
    q11EdgeS003G020082P07LogDown_exact q11EdgeS003G020082P07LogUp_exact q11EdgeS003G020082P07LogY_exact q11EdgeS003G020082P07LogH0_exact q11EdgeS003G020082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P07LogDown = N3.frac (889615726665) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G020082P07LogUp = N3.frac (444807863333) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G020082P07LogY = N3.frac (-209895901111) (1989127354441) := rfl
  have hBridge7 : q11EdgeS003G020082P07LogH0 = N3.frac (3372476228288479770944985234040970038474199319887358747475486515427672963353438780318415025270192007047811468313013538157512748) (3359921550715358607354146464815586331360786052178155914501635434494683170929840314069297383636021674621836213170147203917629465) := rfl
  have hBridge8 : q11EdgeS003G020082P07LogP6 = N3.frac (7312190412983005923660877478976890892258175798415677698425634473210386890639064737890112328985913273391603116296528491249243474655101921) (3836640245176271342752469511539653627747684594584026861404956194025572520379039882918786200490373666859909174444267264770968312462033782940881830881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (889615726665 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 889615726664 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G020082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1989127354441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1989127354440 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-209895901111 : Int) * 1 < (0 : Int) * 1989127354441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209895901110 rfl
  have hBridge16 : q11EdgeS003G020082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G020082P07LogY) = N3.frac (209895901111) (1989127354441) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-209895901111) (1989127354441))
  have hInt18 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3359921550715358607354146464815586331360786052178155914501635434494683170929840314069297383636021674621836213170147203917629465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6683311865303743477672951444330259928241921151459347859822655078784270689472158261947250055855602838910667575832744629527207648595560204065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-209895901111 : Int) * (3372476228288479770944985234040970038474199319887358747475486515427672963353438780318415025270192007047811468313013538157512748 : Int) * (6683311865303743477672951444330259928241921151459347859822655078784270689472158261947250055855602838910667575832744629527207648595560204065 : Int) = (-707868936912037010782792551705618638118094405771980507319095538538820820188881713175506493236368787567290051001999999599513520895929863028 : Int) * 1989127354441 * 3359921550715358607354146464815586331360786052178155914501635434494683170929840314069297383636021674621836213170147203917629465 := rfl
  have hBridge22 : (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogH0) = N3.frac (-707868936912037010782792551705618638118094405771980507319095538538820820188881713175506493236368787567290051001999999599513520895929863028) (6683311865303743477672951444330259928241921151459347859822655078784270689472158261947250055855602838910667575832744629527207648595560204065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6683311865303743477672951444330259928241921151459347859822655078784270689472158261947250055855602838910667575832744629527207648595560204065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6683311865303743477672951444330259928241921151459347859822655078784270689472158261947250055855602838910667575832744629527207648595560204065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-707868936912037010782792551705618638118094405771980507319095538538820820188881713175506493236368787567290051001999999599513520895929863028 : Int) * (6683311865303743477672951444330259928241921151459347859822655078784270689472158261947250055855602838910667575832744629527207648595560204065 : Int) = (-1415737873824074021565585103411237276236188811543961014638191077077641640377763426351012986472737575134580102003999999199027041791859726056 : Int) * 1 * 6683311865303743477672951444330259928241921151459347859822655078784270689472158261947250055855602838910667575832744629527207648595560204065 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogH0)) = N3.frac (-1415737873824074021565585103411237276236188811543961014638191077077641640377763426351012986472737575134580102003999999199027041791859726056) (6683311865303743477672951444330259928241921151459347859822655078784270689472158261947250055855602838910667575832744629527207648595560204065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3836640245176271342752469511539653627747684594584026861404956194025572520379039882918786200490373666859909174444267264770968312462033782940881830881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7631566060829346227717982418608382741227240087088216987702921082587583357361948160857871580240315188848583411927869710772615479149447509915563512963927906292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (209895901111 : Int) * (7312190412983005923660877478976890892258175798415677698425634473210386890639064737890112328985913273391603116296528491249243474655101921 : Int) * (7631566060829346227717982418608382741227240087088216987702921082587583357361948160857871580240315188848583411927869710772615479149447509915563512963927906292521 : Int) = (1534798795828283261876250754426820472175658622865510556660795053776399945495627903817710152189509151343826235275935576751845237209769307641842134231 : Int) * 1989127354441 * 3836640245176271342752469511539653627747684594584026861404956194025572520379039882918786200490373666859909174444267264770968312462033782940881830881 := rfl
  have hBridge32 : ((-q11EdgeS003G020082P07LogY) * q11EdgeS003G020082P07LogP6) = N3.frac (1534798795828283261876250754426820472175658622865510556660795053776399945495627903817710152189509151343826235275935576751845237209769307641842134231) (7631566060829346227717982418608382741227240087088216987702921082587583357361948160857871580240315188848583411927869710772615479149447509915563512963927906292521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1989127354441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-209895901111 : Int) * (-209895901111 : Int) * (3956627632185451642422481 : Int) = (44056289303198691034321 : Int) * 1989127354441 * 1989127354441 := rfl
  have hBridge37 : (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) = N3.frac (44056289303198691034321) (3956627632185451642422481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G020082P07LogY ^ 2) = (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogY) := pow_two q11EdgeS003G020082P07LogY
  have hBridge39 : (q11EdgeS003G020082P07LogY ^ 2) = N3.frac (44056289303198691034321) (3956627632185451642422481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3956627632185451642422481 - (44056289303198691034321 : Int) * 1) * (3956627632185451642422481 : Int) = (3912571342882252951388160 : Int) * 1 * 3956627632185451642422481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G020082P07LogY ^ 2)) = N3.frac (3912571342882252951388160) (3956627632185451642422481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7631566060829346227717982418608382741227240087088216987702921082587583357361948160857871580240315188848583411927869710772615479149447509915563512963927906292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3956627632185451642422481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7546590037440797250872826319712654681553804909998038322043828335820092913472054726156957706786734856198177625248379023031047507429499059457684219810493822402560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3912571342882252951388160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1534798795828283261876250754426820472175658622865510556660795053776399945495627903817710152189509151343826235275935576751845237209769307641842134231 : Int) * 3956627632185451642422481 * (7546590037440797250872826319712654681553804909998038322043828335820092913472054726156957706786734856198177625248379023031047507429499059457684219810493822402560 : Int) = (1534798795828283261876250754426820472175658622865510556660795053776399945495627903817710152189509151343826235275935576751845237209769307641842134231 : Int) * 7631566060829346227717982418608382741227240087088216987702921082587583357361948160857871580240315188848583411927869710772615479149447509915563512963927906292521 * (3912571342882252951388160 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G020082P07LogY) * q11EdgeS003G020082P07LogP6) / ((1 : Rat) - (q11EdgeS003G020082P07LogY ^ 2))) = N3.frac (1534798795828283261876250754426820472175658622865510556660795053776399945495627903817710152189509151343826235275935576751845237209769307641842134231) (7546590037440797250872826319712654681553804909998038322043828335820092913472054726156957706786734856198177625248379023031047507429499059457684219810493822402560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7546590037440797250872826319712654681553804909998038322043828335820092913472054726156957706786734856198177625248379023031047507429499059457684219810493822402560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3773295018720398625436413159856327340776902454999019161021914167910046456736027363078478853393367428099088812624189511515523753714749529728842109905246911201280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1534798795828283261876250754426820472175658622865510556660795053776399945495627903817710152189509151343826235275935576751845237209769307641842134231 : Int) * (3773295018720398625436413159856327340776902454999019161021914167910046456736027363078478853393367428099088812624189511515523753714749529728842109905246911201280 : Int) = (1534798795828283261876250754426820472175658622865510556660795053776399945495627903817710152189509151343826235275935576751845237209769307641842134231 : Int) * 1 * 7546590037440797250872826319712654681553804909998038322043828335820092913472054726156957706786734856198177625248379023031047507429499059457684219810493822402560 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G020082P07LogY) * q11EdgeS003G020082P07LogP6) / ((1 : Rat) - (q11EdgeS003G020082P07LogY ^ 2)))) = N3.frac (1534798795828283261876250754426820472175658622865510556660795053776399945495627903817710152189509151343826235275935576751845237209769307641842134231) (3773295018720398625436413159856327340776902454999019161021914167910046456736027363078478853393367428099088812624189511515523753714749529728842109905246911201280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G020082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G020082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G020082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G020082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((444807863333 : Int) * 1099511627776 - (889615726665 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G020082P07LogUp - q11EdgeS003G020082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (889615726665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (889615726665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (889615726665 : Int) = (1 : Int) * 1099511627776 * (889615726665 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G020082P07LogUp - q11EdgeS003G020082P07LogDown) / q11EdgeS003G020082P07LogDown) = N3.frac (1) (889615726665) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6683311865303743477672951444330259928241921151459347859822655078784270689472158261947250055855602838910667575832744629527207648595560204065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3773295018720398625436413159856327340776902454999019161021914167910046456736027363078478853393367428099088812624189511515523753714749529728842109905246911201280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (871631149324412082475811439926811615719464467104773426196062172787220731506022320871128615133867875890889515716187777160085987108107141367362527388112036487495680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1415737873824074021565585103411237276236188811543961014638191077077641640377763426351012986472737575134580102003999999199027041791859726056 : Int) * 3773295018720398625436413159856327340776902454999019161021914167910046456736027363078478853393367428099088812624189511515523753714749529728842109905246911201280 - (1534798795828283261876250754426820472175658622865510556660795053776399945495627903817710152189509151343826235275935576751845237209769307641842134231 : Int) * 6683311865303743477672951444330259928241921151459347859822655078784270689472158261947250055855602838910667575832744629527207648595560204065) * (871631149324412082475811439926811615719464467104773426196062172787220731506022320871128615133867875890889515716187777160085987108107141367362527388112036487495680 : Int) = (-184639181138925301323085867518198116507637653349360118880558947184471842776871857648040188724120281761336940208780840544924900567865628806110096536228127617070593 : Int) * 6683311865303743477672951444330259928241921151459347859822655078784270689472158261947250055855602838910667575832744629527207648595560204065 * 3773295018720398625436413159856327340776902454999019161021914167910046456736027363078478853393367428099088812624189511515523753714749529728842109905246911201280 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082P07LogY) * q11EdgeS003G020082P07LogP6) / ((1 : Rat) - (q11EdgeS003G020082P07LogY ^ 2))))) = N3.frac (-184639181138925301323085867518198116507637653349360118880558947184471842776871857648040188724120281761336940208780840544924900567865628806110096536228127617070593) (871631149324412082475811439926811615719464467104773426196062172787220731506022320871128615133867875890889515716187777160085987108107141367362527388112036487495680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G020082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (871631149324412082475811439926811615719464467104773426196062172787220731506022320871128615133867875890889515716187777160085987108107141367362527388112036487495680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (83125224049035270927029747002297555515238234243848173732382027891847680235483390891182767403971469487275077411288049427040671072779382836090328921138003968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-184639181138925301323085867518198116507637653349360118880558947184471842776871857648040188724120281761336940208780840544924900567865628806110096536228127617070593 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 871631149324412082475811439926811615719464467104773426196062172787220731506022320871128615133867875890889515716187777160085987108107141367362527388112036487495680) * (83125224049035270927029747002297555515238234243848173732382027891847680235483390891182767403971469487275077411288049427040671072779382836090328921138003968000000000000000000000 : Int) = (40009450197555123558893537932619316241027798760683210194463639190358752627599172295327616036636174038711497492139919467269817275162981506739951101555792509254615208877102126031 : Int) * 871631149324412082475811439926811615719464467104773426196062172787220731506022320871128615133867875890889515716187777160085987108107141367362527388112036487495680 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082P07LogY) * q11EdgeS003G020082P07LogP6) / ((1 : Rat) - (q11EdgeS003G020082P07LogY ^ 2))))) + ((q11EdgeS003G020082P07LogK : Rat) * L2.lo)) = N3.frac (40009450197555123558893537932619316241027798760683210194463639190358752627599172295327616036636174038711497492139919467269817275162981506739951101555792509254615208877102126031) (83125224049035270927029747002297555515238234243848173732382027891847680235483390891182767403971469487275077411288049427040671072779382836090328921138003968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6683311865303743477672951444330259928241921151459347859822655078784270689472158261947250055855602838910667575832744629527207648595560204065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3773295018720398625436413159856327340776902454999019161021914167910046456736027363078478853393367428099088812624189511515523753714749529728842109905246911201280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (871631149324412082475811439926811615719464467104773426196062172787220731506022320871128615133867875890889515716187777160085987108107141367362527388112036487495680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1415737873824074021565585103411237276236188811543961014638191077077641640377763426351012986472737575134580102003999999199027041791859726056 : Int) * 3773295018720398625436413159856327340776902454999019161021914167910046456736027363078478853393367428099088812624189511515523753714749529728842109905246911201280 + (1534798795828283261876250754426820472175658622865510556660795053776399945495627903817710152189509151343826235275935576751845237209769307641842134231 : Int) * 6683311865303743477672951444330259928241921151459347859822655078784270689472158261947250055855602838910667575832744629527207648595560204065) * (871631149324412082475811439926811615719464467104773426196062172787220731506022320871128615133867875890889515716187777160085987108107141367362527388112036487495680 : Int) = (-184639181138216224279413200651211288659092462291214964596795081307294555462027160873221208632556499671025386980859992824227418331406276306519183116097596551055871 : Int) * 6683311865303743477672951444330259928241921151459347859822655078784270689472158261947250055855602838910667575832744629527207648595560204065 * 3773295018720398625436413159856327340776902454999019161021914167910046456736027363078478853393367428099088812624189511515523753714749529728842109905246911201280 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P07LogY) * q11EdgeS003G020082P07LogP6) / ((1 : Rat) - (q11EdgeS003G020082P07LogY ^ 2))))) = N3.frac (-184639181138216224279413200651211288659092462291214964596795081307294555462027160873221208632556499671025386980859992824227418331406276306519183116097596551055871) (871631149324412082475811439926811615719464467104773426196062172787220731506022320871128615133867875890889515716187777160085987108107141367362527388112036487495680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (871631149324412082475811439926811615719464467104773426196062172787220731506022320871128615133867875890889515716187777160085987108107141367362527388112036487495680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (889615726665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (871631149324412082475811439926811615719464467104773426196062172787220731506022320871128615133867875890889515716187777160085987108107141367362527388112036487495680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-184639181138216224279413200651211288659092462291214964596795081307294555462027160873221208632556499671025386980859992824227418331406276306519183116097596551055871 : Int) * 889615726665 + (1 : Int) * 871631149324412082475811439926811615719464467104773426196062172787220731506022320871128615133867875890889515716187777160085987108107141367362527388112036487495680) * (871631149324412082475811439926811615719464467104773426196062172787220731506022320871128615133867875890889515716187777160085987108107141367362527388112036487495680 : Int) = (-184639181137236440398352564138170951331742892379237036639573413066861884881179655941364336824979765283243960207817268181966793669228518685854214876063181233441279 : Int) * 871631149324412082475811439926811615719464467104773426196062172787220731506022320871128615133867875890889515716187777160085987108107141367362527388112036487495680 * 889615726665 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P07LogY) * q11EdgeS003G020082P07LogP6) / ((1 : Rat) - (q11EdgeS003G020082P07LogY ^ 2))))) + ((q11EdgeS003G020082P07LogUp - q11EdgeS003G020082P07LogDown) / q11EdgeS003G020082P07LogDown)) = N3.frac (-184639181137236440398352564138170951331742892379237036639573413066861884881179655941364336824979765283243960207817268181966793669228518685854214876063181233441279) (871631149324412082475811439926811615719464467104773426196062172787220731506022320871128615133867875890889515716187777160085987108107141367362527388112036487495680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G020082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (871631149324412082475811439926811615719464467104773426196062172787220731506022320871128615133867875890889515716187777160085987108107141367362527388112036487495680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (83125224049035270927029747002297555515238234243848173732382027891847680235483390891182767403971469487275077411288049427040671072779382836090328921138003968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-184639181137236440398352564138170951331742892379237036639573413066861884881179655941364336824979765283243960207817268181966793669228518685854214876063181233441279 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 871631149324412082475811439926811615719464467104773426196062172787220731506022320871128615133867875890889515716187777160085987108107141367362527388112036487495680) * (83125224049035270927029747002297555515238234243848173732382027891847680235483390891182767403971469487275077411288049427040671072779382836090328921138003968000000000000000000000 : Int) = (40009450197716185887766689190072431442822477678572795103588490282193272139955764843646771980568377217018468910148479670712295113140705381539294939987442053493342447283103411249 : Int) * 871631149324412082475811439926811615719464467104773426196062172787220731506022320871128615133867875890889515716187777160085987108107141367362527388112036487495680 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P07LogY) * q11EdgeS003G020082P07LogP6) / ((1 : Rat) - (q11EdgeS003G020082P07LogY ^ 2))))) + ((q11EdgeS003G020082P07LogUp - q11EdgeS003G020082P07LogDown) / q11EdgeS003G020082P07LogDown)) + ((q11EdgeS003G020082P07LogK : Rat) * L2.hi)) = N3.frac (40009450197716185887766689190072431442822477678572795103588490282193272139955764843646771980568377217018468910148479670712295113140705381539294939987442053493342447283103411249) (83125224049035270927029747002297555515238234243848173732382027891847680235483390891182767403971469487275077411288049427040671072779382836090328921138003968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (83125224049035270927029747002297555515238234243848173732382027891847680235483390891182767403971469487275077411288049427040671072779382836090328921138003968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (529211875413 : Int) * 83125224049035270927029747002297555515238234243848173732382027891847680235483390891182767403971469487275077411288049427040671072779382836090328921138003968000000000000000000000 ≤ (40009450197555123558893537932619316241027798760683210194463639190358752627599172295327616036636174038711497492139919467269817275162981506739951101555792509254615208877102126031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20873479049872609057062033427881126955461931838936481015313235826784311170555564044254617082161389386802845768553893756898887084963001774777649839533873968988803726135112237056 rfl
  have hInt115 : (40009450197555123558893537932619316241027798760683210194463639190358752627599172295327616036636174038711497492139919467269817275162981506739951101555792509254615208877102126031 : Int) * 1099511627776 < ((529211875413 : Int)+1) * 83125224049035270927029747002297555515238234243848173732382027891847680235483390891182767403971469487275077411288049427040671072779382836090328921138003968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62251744999162661869967713574416428559776302404911692717068792065063369064927826846928150321810080100472231642734155670141783987816381061312679081604129999011196273864887762943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082P07LogY) * q11EdgeS003G020082P07LogP6) / ((1 : Rat) - (q11EdgeS003G020082P07LogY ^ 2))))) + ((q11EdgeS003G020082P07LogK : Rat) * L2.lo))) = N3.frac (529211875413) 1099511627776 := root129_rdn_cert (529211875413 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (83125224049035270927029747002297555515238234243848173732382027891847680235483390891182767403971469487275077411288049427040671072779382836090328921138003968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((529211875416 : Int)-1) * 83125224049035270927029747002297555515238234243848173732382027891847680235483390891182767403971469487275077411288049427040671072779382836090328921138003968000000000000000000000 < (40009450197716185887766689190072431442822477678572795103588490282193272139955764843646771980568377217018468910148479670712295113140705381539294939987442053493342447283103411249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31712934344514050107938486950604149469033213420070193147132591101119769266775866937171589040477366035551640535110321320509914547488805273295929299949374671240500403326339252223 rfl
  have hInt119 : (40009450197716185887766689190072431442822477678572795103588490282193272139955764843646771980568377217018468910148479670712295113140705381539294939987442053493342447283103411249 : Int) * 1099511627776 ≤ (529211875416 : Int) * 83125224049035270927029747002297555515238234243848173732382027891847680235483390891182767403971469487275077411288049427040671072779382836090328921138003968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51412289704521220819091260051693406046205020823777980585249436790727910968707523954011178363494103451723436876177728106530756525290577562794399621188629296759499596673660747776 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P07LogY) * q11EdgeS003G020082P07LogP6) / ((1 : Rat) - (q11EdgeS003G020082P07LogY ^ 2))))) + ((q11EdgeS003G020082P07LogUp - q11EdgeS003G020082P07LogDown) / q11EdgeS003G020082P07LogDown)) + ((q11EdgeS003G020082P07LogK : Rat) * L2.hi))) = N3.frac (529211875416) 1099511627776 := root129_rup_cert (529211875416 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G020082P07LogPositive.lo = N3.frac (529211875413) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G020082P07LogPositive.hi = N3.frac (66151484427) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (529211875413 : Int) * 1099511627776 = (529211875413 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082P07LogY) * q11EdgeS003G020082P07LogP6) / ((1 : Rat) - (q11EdgeS003G020082P07LogY ^ 2))))) + ((q11EdgeS003G020082P07LogK : Rat) * L2.lo))) = q11EdgeS003G020082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (529211875416 : Int) * 137438953472 = (66151484427 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G020082P07LogY * q11EdgeS003G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P07LogY) * q11EdgeS003G020082P07LogP6) / ((1 : Rat) - (q11EdgeS003G020082P07LogY ^ 2))))) + ((q11EdgeS003G020082P07LogUp - q11EdgeS003G020082P07LogDown) / q11EdgeS003G020082P07LogDown)) + ((q11EdgeS003G020082P07LogK : Rat) * L2.hi))) = q11EdgeS003G020082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G020082P07LogValue : QI := ⟨((529211875413 : Rat) / 1099511627776), ((66151484427 : Rat) / 137438953472)⟩
theorem q11EdgeS003G020082P07LogValue_exact : logI q11EdgeS003G020082P07LogArgument = q11EdgeS003G020082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G020082P07LogArgument q11EdgeS003G020082P07LogK q11EdgeS003G020082P07LogPositive q11EdgeS003G020082P07LogValue q11EdgeS003G020082P07LogK_exact q11EdgeS003G020082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P07LogArgument = N3.frac (41012169512550031477771102711843754325449) (25344289622884559680578649597787250390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25344289622884559680578649597787250390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25344289622884559680578649597787250390624 rfl
  have hInt7 : (0 : Int) * 25344289622884559680578649597787250390625 < (41012169512550031477771102711843754325449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41012169512550031477771102711843754325448 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G020082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082P07LogPositive.lo = N3.frac (529211875413) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G020082P07LogPositive.hi = N3.frac (66151484427) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G020082P07LogValue.lo = N3.frac (529211875413) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G020082P07LogValue.hi = N3.frac (66151484427) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (529211875413 : Int) * 1099511627776 = (529211875413 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G020082P07LogPositive.lo = q11EdgeS003G020082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (66151484427 : Int) * 137438953472 = (66151484427 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G020082P07LogPositive.hi = q11EdgeS003G020082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G020082P07AtanMagnitude : Rat := ((196458313274000692643 : Rat) / 49155881215625000000)
def q11EdgeS003G020082P07AtanReduced : Rat := ((49155881215625000000 : Rat) / 196458313274000692643)
def q11EdgeS003G020082P07AtanRatio : Rat := ((165211588499307357 : Rat) / 834989134311627770572)
def q11EdgeS003G020082P07AtanDown : Rat := ((217550211 : Rat) / 1099511627776)
def q11EdgeS003G020082P07AtanUp : Rat := ((54387553 : Rat) / 274877906944)
def q11EdgeS003G020082P07AtanIndex : Nat := 1
theorem q11EdgeS003G020082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G020082P07AtanArgument = q11EdgeS003G020082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G020082P07AtanArgument = N3.frac (196458313274000692643) (49155881215625000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49155881215625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49155881215624999999 rfl
  have hInt5 : (0 : Int) * 49155881215625000000 ≤ (196458313274000692643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196458313274000692643 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G020082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G020082P07AtanMagnitude = N3.frac (196458313274000692643) (49155881215625000000) := rfl
  have hInt8 : (49155881215625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49155881215625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (196458313274000692643 : Int) * 49155881215625000000 = (196458313274000692643 : Int) * 49155881215625000000 := rfl
  have hBridge11 : q11EdgeS003G020082P07AtanArgument = q11EdgeS003G020082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G020082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G020082P07AtanMagnitude = q11EdgeS003G020082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G020082P07AtanMagnitude = N3.frac (196458313274000692643) (49155881215625000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49155881215625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49155881215624999999 rfl
  have hInt5 : (1 : Int) * 49155881215625000000 < (196458313274000692643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147302432058375692642 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G020082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (49155881215625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (196458313274000692643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (196458313274000692643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 49155881215625000000 * (196458313274000692643 : Int) = (49155881215625000000 : Int) * 1 * (196458313274000692643 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G020082P07AtanMagnitude) = N3.frac (49155881215625000000) (196458313274000692643) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G020082P07AtanReduced = N3.frac (49155881215625000000) (196458313274000692643) := rfl
  have hInt14 : (196458313274000692643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (196458313274000692643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (49155881215625000000 : Int) * 196458313274000692643 = (49155881215625000000 : Int) * 196458313274000692643 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G020082P07AtanMagnitude) = q11EdgeS003G020082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G020082P07AtanIndex_exact : atIdx q11EdgeS003G020082P07AtanReduced = q11EdgeS003G020082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G020082P07AtanReduced = N3.frac (49155881215625000000) (196458313274000692643) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (196458313274000692643 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196458313274000692642 rfl
  have hInt12 : (1 : Int) * 196458313274000692643 ≤ (49155881215625000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196788736450999307357 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G020082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (196458313274000692643 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196458313274000692642 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (49155881215625000000 : Int) * 8 < (3 : Int) * 196458313274000692643 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196127890097002077928 rfl
  have hBridge25 : q11EdgeS003G020082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G020082P07AtanIndex]
theorem q11EdgeS003G020082P07AtanRatio_exact : (q11EdgeS003G020082P07AtanReduced - (q11EdgeS003G020082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G020082P07AtanReduced * ((q11EdgeS003G020082P07AtanIndex : Rat) / 4)) = q11EdgeS003G020082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G020082P07AtanReduced = N3.frac (49155881215625000000) (196458313274000692643) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G020082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G020082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G020082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G020082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (196458313274000692643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (785833253096002770572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((49155881215625000000 : Int) * 4 - (1 : Int) * 196458313274000692643) * (785833253096002770572 : Int) = (165211588499307357 : Int) * 196458313274000692643 * 4 := rfl
  have hBridge16 : (q11EdgeS003G020082P07AtanReduced - ((q11EdgeS003G020082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (165211588499307357) (785833253096002770572) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (196458313274000692643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (196458313274000692643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49155881215625000000 : Int) * (1 : Int) * (196458313274000692643 : Int) = (12288970303906250000 : Int) * 196458313274000692643 * 4 := rfl
  have hBridge22 : (q11EdgeS003G020082P07AtanReduced * ((q11EdgeS003G020082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (12288970303906250000) (196458313274000692643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (196458313274000692643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (196458313274000692643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 196458313274000692643 + (12288970303906250000 : Int) * 1) * (196458313274000692643 : Int) = (208747283577906942643 : Int) * 1 * 196458313274000692643 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G020082P07AtanReduced * ((q11EdgeS003G020082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (208747283577906942643) (196458313274000692643) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (785833253096002770572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (196458313274000692643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (834989134311627770572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (208747283577906942643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (165211588499307357 : Int) * 196458313274000692643 * (834989134311627770572 : Int) = (165211588499307357 : Int) * 785833253096002770572 * (208747283577906942643 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082P07AtanReduced - ((q11EdgeS003G020082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082P07AtanReduced * ((q11EdgeS003G020082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (165211588499307357) (834989134311627770572) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G020082P07AtanRatio = N3.frac (165211588499307357) (834989134311627770572) := rfl
  have hInt35 : (834989134311627770572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (834989134311627770572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (165211588499307357 : Int) * 834989134311627770572 = (165211588499307357 : Int) * 834989134311627770572 := rfl
  have hBridge38 : ((q11EdgeS003G020082P07AtanReduced - ((q11EdgeS003G020082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082P07AtanReduced * ((q11EdgeS003G020082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G020082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G020082P07AtanDown_exact : rdn q11EdgeS003G020082P07AtanRatio = q11EdgeS003G020082P07AtanDown := by
  have hBridge1 : q11EdgeS003G020082P07AtanRatio = N3.frac (165211588499307357) (834989134311627770572) := rfl
  have hInt2 : 0 < (834989134311627770572 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (217550211 : Int) * 834989134311627770572 ≤ (165211588499307357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 246130151902204157340 rfl
  have hInt4 : (165211588499307357 : Int) * 1099511627776 < ((217550211 : Int)+1) * 834989134311627770572 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 588858982409423613231 rfl
  have hBridge5 : (rdn q11EdgeS003G020082P07AtanRatio) = N3.frac (217550211) 1099511627776 := root129_rdn_cert (217550211 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082P07AtanDown = N3.frac (217550211) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (217550211 : Int) * 1099511627776 = (217550211 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G020082P07AtanRatio) = q11EdgeS003G020082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G020082P07AtanUp_exact : rup q11EdgeS003G020082P07AtanRatio = q11EdgeS003G020082P07AtanUp := by
  have hBridge1 : q11EdgeS003G020082P07AtanRatio = N3.frac (165211588499307357) (834989134311627770572) := rfl
  have hInt2 : 0 < (834989134311627770572 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((217550212 : Int)-1) * 834989134311627770572 < (165211588499307357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 246130151902204157339 rfl
  have hInt4 : (165211588499307357 : Int) * 1099511627776 ≤ (217550212 : Int) * 834989134311627770572 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 588858982409423613232 rfl
  have hBridge5 : (rup q11EdgeS003G020082P07AtanRatio) = N3.frac (217550212) 1099511627776 := root129_rup_cert (217550212 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082P07AtanUp = N3.frac (54387553) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (217550212 : Int) * 274877906944 = (54387553 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G020082P07AtanRatio) = q11EdgeS003G020082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G020082P07AtanH0 : Rat := ((994166190089961641417873538366603291635795071859257338786738872909980627354111126290561836412425120919923050356027827943397 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G020082P07AtanH1 : Rat := ((822354989512983380910106973888662860482735315476308067926764298124754381015669607466288804288710409 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G020082P07AtanH2 : Rat := ((136047220183580906607217892960869675533710467820819878849789537268423349077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G020082P07AtanH3 : Rat := ((16076517521123953292238367929169363781064239636535 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G020082P07AtanH4 : Rat := ((13298183589808072166467247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G020082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082P07AtanP1 : Rat := ((47328094306144521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G020082P07AtanP2 : Rat := ((2239948510651309428670415738319441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G020082P07AtanP3 : Rat := ((106012494353013137721208254145349998754120609932761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G020082P07AtanP4 : Rat := ((5017369330369019269022702000133346910509342860165897191626958552481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G020082P07AtanP5 : Rat := ((237462528836462128978031885751024297071761192808873073829915283571805137950149106601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G020082P07AtanP6 : Rat := ((11238648958947642413799802834441529714070297165206501871152262290380099278257077294315468612941083121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G020082P07AtanH6_exact : hsum (-q11EdgeS003G020082P07AtanDown ^ 2) 6 0 = q11EdgeS003G020082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G020082P07AtanDown = N3.frac (217550211) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (217550211 : Int) * (217550211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47328094306144521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P07AtanDown ^ 2) = (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) := pow_two q11EdgeS003G020082P07AtanDown
  have hBridge8 : (q11EdgeS003G020082P07AtanDown ^ 2) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P07AtanDown ^ 2)) = N3.frac (-47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G020082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G020082P07AtanH5_exact : hsum (-q11EdgeS003G020082P07AtanDown ^ 2) 5 1 = q11EdgeS003G020082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G020082P07AtanDown = N3.frac (217550211) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (217550211 : Int) * (217550211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47328094306144521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P07AtanDown ^ 2) = (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) := pow_two q11EdgeS003G020082P07AtanDown
  have hBridge8 : (q11EdgeS003G020082P07AtanDown ^ 2) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P07AtanDown ^ 2)) = N3.frac (-47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-47328094306144521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P07AtanDown ^ 2)) * q11EdgeS003G020082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082P07AtanDown ^ 2)) * q11EdgeS003G020082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082P07AtanDown ^ 2)) * q11EdgeS003G020082P07AtanH6)) = q11EdgeS003G020082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P07AtanDown ^ 2) 5 0 q11EdgeS003G020082P07AtanH6 q11EdgeS003G020082P07AtanH5 q11EdgeS003G020082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_84cfc0661e875211 : q11EdgeS003G020082P07AtanH4 = N3.frac (13298183589808072166467247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G020082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P07AtanH4_exact : hsum (-q11EdgeS003G020082P07AtanDown ^ 2) 4 2 = q11EdgeS003G020082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G020082P07AtanDown = N3.frac (217550211) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (217550211 : Int) * (217550211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47328094306144521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P07AtanDown ^ 2) = (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) := pow_two q11EdgeS003G020082P07AtanDown
  have hBridge8 : (q11EdgeS003G020082P07AtanDown ^ 2) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P07AtanDown ^ 2)) = N3.frac (-47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P07AtanH4 = N3.frac (13298183589808072166467247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_84cfc0661e875211
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-47328094306144521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-47328094306144521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P07AtanDown ^ 2)) * q11EdgeS003G020082P07AtanH5) = N3.frac (-47328094306144521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-47328094306144521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298183589808072166467247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082P07AtanDown ^ 2)) * q11EdgeS003G020082P07AtanH5)) = N3.frac (13298183589808072166467247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298183589808072166467247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298183589808072166467247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082P07AtanDown ^ 2)) * q11EdgeS003G020082P07AtanH5)) = q11EdgeS003G020082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P07AtanDown ^ 2) 4 1 q11EdgeS003G020082P07AtanH5 q11EdgeS003G020082P07AtanH4 q11EdgeS003G020082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cfaabef161af4c5e : q11EdgeS003G020082P07AtanH3 = N3.frac (16076517521123953292238367929169363781064239636535) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G020082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P07AtanH3_exact : hsum (-q11EdgeS003G020082P07AtanDown ^ 2) 3 3 = q11EdgeS003G020082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G020082P07AtanDown = N3.frac (217550211) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (217550211 : Int) * (217550211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47328094306144521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P07AtanDown ^ 2) = (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) := pow_two q11EdgeS003G020082P07AtanDown
  have hBridge8 : (q11EdgeS003G020082P07AtanDown ^ 2) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P07AtanDown ^ 2)) = N3.frac (-47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P07AtanH3 = N3.frac (16076517521123953292238367929169363781064239636535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cfaabef161af4c5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P07AtanH4 = N3.frac (13298183589808072166467247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_84cfc0661e875211
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-47328094306144521 : Int) * (13298183589808072166467247 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-69930854115428880747244249919307288333743 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P07AtanDown ^ 2)) * q11EdgeS003G020082P07AtanH4) = N3.frac (-69930854115428880747244249919307288333743) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-69930854115428880747244249919307288333743 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076517521123953292238367929169363781064239636535 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082P07AtanDown ^ 2)) * q11EdgeS003G020082P07AtanH4)) = N3.frac (16076517521123953292238367929169363781064239636535) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076517521123953292238367929169363781064239636535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076517521123953292238367929169363781064239636535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082P07AtanDown ^ 2)) * q11EdgeS003G020082P07AtanH4)) = q11EdgeS003G020082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P07AtanDown ^ 2) 3 2 q11EdgeS003G020082P07AtanH4 q11EdgeS003G020082P07AtanH3 q11EdgeS003G020082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8ba6bec0b4dd160a : q11EdgeS003G020082P07AtanH2 = N3.frac (136047220183580906607217892960869675533710467820819878849789537268423349077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G020082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P07AtanH2_exact : hsum (-q11EdgeS003G020082P07AtanDown ^ 2) 2 4 = q11EdgeS003G020082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G020082P07AtanDown = N3.frac (217550211) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (217550211 : Int) * (217550211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47328094306144521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P07AtanDown ^ 2) = (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) := pow_two q11EdgeS003G020082P07AtanDown
  have hBridge8 : (q11EdgeS003G020082P07AtanDown ^ 2) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P07AtanDown ^ 2)) = N3.frac (-47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P07AtanH2 = N3.frac (136047220183580906607217892960869675533710467820819878849789537268423349077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8ba6bec0b4dd160a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P07AtanH3 = N3.frac (16076517521123953292238367929169363781064239636535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cfaabef161af4c5e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-47328094306144521 : Int) * (16076517521123953292238367929169363781064239636535 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-760870937354139202919267010037001158447720556185114828046221674735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P07AtanDown ^ 2)) * q11EdgeS003G020082P07AtanH3) = N3.frac (-760870937354139202919267010037001158447720556185114828046221674735) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-760870937354139202919267010037001158447720556185114828046221674735 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136047220183580906607217892960869675533710467820819878849789537268423349077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082P07AtanDown ^ 2)) * q11EdgeS003G020082P07AtanH3)) = N3.frac (136047220183580906607217892960869675533710467820819878849789537268423349077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136047220183580906607217892960869675533710467820819878849789537268423349077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136047220183580906607217892960869675533710467820819878849789537268423349077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082P07AtanDown ^ 2)) * q11EdgeS003G020082P07AtanH3)) = q11EdgeS003G020082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P07AtanDown ^ 2) 2 3 q11EdgeS003G020082P07AtanH3 q11EdgeS003G020082P07AtanH2 q11EdgeS003G020082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fb33ff4f95f1fbd4 : q11EdgeS003G020082P07AtanH1 = N3.frac (822354989512983380910106973888662860482735315476308067926764298124754381015669607466288804288710409) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G020082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P07AtanH1_exact : hsum (-q11EdgeS003G020082P07AtanDown ^ 2) 1 5 = q11EdgeS003G020082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G020082P07AtanDown = N3.frac (217550211) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (217550211 : Int) * (217550211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47328094306144521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P07AtanDown ^ 2) = (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) := pow_two q11EdgeS003G020082P07AtanDown
  have hBridge8 : (q11EdgeS003G020082P07AtanDown ^ 2) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P07AtanDown ^ 2)) = N3.frac (-47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P07AtanH1 = N3.frac (822354989512983380910106973888662860482735315476308067926764298124754381015669607466288804288710409) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb33ff4f95f1fbd4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P07AtanH2 = N3.frac (136047220183580906607217892960869675533710467820819878849789537268423349077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8ba6bec0b4dd160a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-47328094306144521 : Int) * (136047220183580906607217892960869675533710467820819878849789537268423349077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-6438855666937325460995538234546435308543667749500948906962266737803292334764183866393957117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P07AtanDown ^ 2)) * q11EdgeS003G020082P07AtanH2) = N3.frac (-6438855666937325460995538234546435308543667749500948906962266737803292334764183866393957117) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-6438855666937325460995538234546435308543667749500948906962266737803292334764183866393957117 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822354989512983380910106973888662860482735315476308067926764298124754381015669607466288804288710409 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082P07AtanDown ^ 2)) * q11EdgeS003G020082P07AtanH2)) = N3.frac (822354989512983380910106973888662860482735315476308067926764298124754381015669607466288804288710409) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822354989512983380910106973888662860482735315476308067926764298124754381015669607466288804288710409 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822354989512983380910106973888662860482735315476308067926764298124754381015669607466288804288710409 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082P07AtanDown ^ 2)) * q11EdgeS003G020082P07AtanH2)) = q11EdgeS003G020082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P07AtanDown ^ 2) 1 4 q11EdgeS003G020082P07AtanH2 q11EdgeS003G020082P07AtanH1 q11EdgeS003G020082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7b1180fbef9b0472 : q11EdgeS003G020082P07AtanH0 = N3.frac (994166190089961641417873538366603291635795071859257338786738872909980627354111126290561836412425120919923050356027827943397) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G020082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P07AtanH0_exact : hsum (-q11EdgeS003G020082P07AtanDown ^ 2) 0 6 = q11EdgeS003G020082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G020082P07AtanDown = N3.frac (217550211) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (217550211 : Int) * (217550211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47328094306144521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P07AtanDown ^ 2) = (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) := pow_two q11EdgeS003G020082P07AtanDown
  have hBridge8 : (q11EdgeS003G020082P07AtanDown ^ 2) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P07AtanDown ^ 2)) = N3.frac (-47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P07AtanH0 = N3.frac (994166190089961641417873538366603291635795071859257338786738872909980627354111126290561836412425120919923050356027827943397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7b1180fbef9b0472
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P07AtanH1 = N3.frac (822354989512983380910106973888662860482735315476308067926764298124754381015669607466288804288710409) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb33ff4f95f1fbd4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-47328094306144521 : Int) * (822354989512983380910106973888662860482735315476308067926764298124754381015669607466288804288710409 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-12973498165599655342854556279981141658379993713653064979358168707122372733641851624600427944182899670853479957006363 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P07AtanDown ^ 2)) * q11EdgeS003G020082P07AtanH1) = N3.frac (-12973498165599655342854556279981141658379993713653064979358168707122372733641851624600427944182899670853479957006363) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-12973498165599655342854556279981141658379993713653064979358168707122372733641851624600427944182899670853479957006363 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994166190089961641417873538366603291635795071859257338786738872909980627354111126290561836412425120919923050356027827943397 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082P07AtanDown ^ 2)) * q11EdgeS003G020082P07AtanH1)) = N3.frac (994166190089961641417873538366603291635795071859257338786738872909980627354111126290561836412425120919923050356027827943397) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994166190089961641417873538366603291635795071859257338786738872909980627354111126290561836412425120919923050356027827943397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994166190089961641417873538366603291635795071859257338786738872909980627354111126290561836412425120919923050356027827943397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082P07AtanDown ^ 2)) * q11EdgeS003G020082P07AtanH1)) = q11EdgeS003G020082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P07AtanDown ^ 2) 0 5 q11EdgeS003G020082P07AtanH1 q11EdgeS003G020082P07AtanH0 q11EdgeS003G020082P07AtanH1_exact hBridge33
theorem q11EdgeS003G020082P07AtanP0_exact : (q11EdgeS003G020082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G020082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G020082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_802f1aaef9fc47ea : q11EdgeS003G020082P07AtanP1 = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G020082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P07AtanP1_exact : (q11EdgeS003G020082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G020082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G020082P07AtanP1 = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_802f1aaef9fc47ea
  have hBridge2 : q11EdgeS003G020082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082P07AtanDown = N3.frac (217550211) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (217550211 : Int) * (217550211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47328094306144521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P07AtanDown ^ 2) = (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) := pow_two q11EdgeS003G020082P07AtanDown
  have hBridge10 : (q11EdgeS003G020082P07AtanDown ^ 2) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (47328094306144521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47328094306144521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P07AtanP0 * (q11EdgeS003G020082P07AtanDown ^ 2)) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47328094306144521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (47328094306144521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P07AtanP0 * (q11EdgeS003G020082P07AtanDown ^ 2)) = q11EdgeS003G020082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P07AtanDown ^ 2) 0 q11EdgeS003G020082P07AtanP0 q11EdgeS003G020082P07AtanP1 q11EdgeS003G020082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ee70e6c8079f99ae : q11EdgeS003G020082P07AtanP2 = N3.frac (2239948510651309428670415738319441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G020082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P07AtanP2_exact : (q11EdgeS003G020082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G020082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G020082P07AtanP2 = N3.frac (2239948510651309428670415738319441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee70e6c8079f99ae
  have hBridge2 : q11EdgeS003G020082P07AtanP1 = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_802f1aaef9fc47ea
  have hBridge3 : q11EdgeS003G020082P07AtanDown = N3.frac (217550211) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (217550211 : Int) * (217550211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47328094306144521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P07AtanDown ^ 2) = (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) := pow_two q11EdgeS003G020082P07AtanDown
  have hBridge10 : (q11EdgeS003G020082P07AtanDown ^ 2) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47328094306144521 : Int) * (47328094306144521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2239948510651309428670415738319441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P07AtanP1 * (q11EdgeS003G020082P07AtanDown ^ 2)) = N3.frac (2239948510651309428670415738319441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2239948510651309428670415738319441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2239948510651309428670415738319441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P07AtanP1 * (q11EdgeS003G020082P07AtanDown ^ 2)) = q11EdgeS003G020082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P07AtanDown ^ 2) 1 q11EdgeS003G020082P07AtanP1 q11EdgeS003G020082P07AtanP2 q11EdgeS003G020082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1fd71859a491a8d2 : q11EdgeS003G020082P07AtanP3 = N3.frac (106012494353013137721208254145349998754120609932761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G020082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P07AtanP3_exact : (q11EdgeS003G020082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G020082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G020082P07AtanP3 = N3.frac (106012494353013137721208254145349998754120609932761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1fd71859a491a8d2
  have hBridge2 : q11EdgeS003G020082P07AtanP2 = N3.frac (2239948510651309428670415738319441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee70e6c8079f99ae
  have hBridge3 : q11EdgeS003G020082P07AtanDown = N3.frac (217550211) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (217550211 : Int) * (217550211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47328094306144521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P07AtanDown ^ 2) = (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) := pow_two q11EdgeS003G020082P07AtanDown
  have hBridge10 : (q11EdgeS003G020082P07AtanDown ^ 2) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2239948510651309428670415738319441 : Int) * (47328094306144521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (106012494353013137721208254145349998754120609932761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P07AtanP2 * (q11EdgeS003G020082P07AtanDown ^ 2)) = N3.frac (106012494353013137721208254145349998754120609932761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106012494353013137721208254145349998754120609932761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (106012494353013137721208254145349998754120609932761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P07AtanP2 * (q11EdgeS003G020082P07AtanDown ^ 2)) = q11EdgeS003G020082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P07AtanDown ^ 2) 2 q11EdgeS003G020082P07AtanP2 q11EdgeS003G020082P07AtanP3 q11EdgeS003G020082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2a6b9a88c9ce8c53 : q11EdgeS003G020082P07AtanP4 = N3.frac (5017369330369019269022702000133346910509342860165897191626958552481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G020082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P07AtanP4_exact : (q11EdgeS003G020082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G020082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G020082P07AtanP4 = N3.frac (5017369330369019269022702000133346910509342860165897191626958552481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2a6b9a88c9ce8c53
  have hBridge2 : q11EdgeS003G020082P07AtanP3 = N3.frac (106012494353013137721208254145349998754120609932761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1fd71859a491a8d2
  have hBridge3 : q11EdgeS003G020082P07AtanDown = N3.frac (217550211) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (217550211 : Int) * (217550211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47328094306144521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P07AtanDown ^ 2) = (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) := pow_two q11EdgeS003G020082P07AtanDown
  have hBridge10 : (q11EdgeS003G020082P07AtanDown ^ 2) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106012494353013137721208254145349998754120609932761 : Int) * (47328094306144521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5017369330369019269022702000133346910509342860165897191626958552481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P07AtanP3 * (q11EdgeS003G020082P07AtanDown ^ 2)) = N3.frac (5017369330369019269022702000133346910509342860165897191626958552481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5017369330369019269022702000133346910509342860165897191626958552481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5017369330369019269022702000133346910509342860165897191626958552481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P07AtanP3 * (q11EdgeS003G020082P07AtanDown ^ 2)) = q11EdgeS003G020082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P07AtanDown ^ 2) 3 q11EdgeS003G020082P07AtanP3 q11EdgeS003G020082P07AtanP4 q11EdgeS003G020082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1e7cdf552412f238 : q11EdgeS003G020082P07AtanP5 = N3.frac (237462528836462128978031885751024297071761192808873073829915283571805137950149106601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G020082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P07AtanP5_exact : (q11EdgeS003G020082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G020082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G020082P07AtanP5 = N3.frac (237462528836462128978031885751024297071761192808873073829915283571805137950149106601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e7cdf552412f238
  have hBridge2 : q11EdgeS003G020082P07AtanP4 = N3.frac (5017369330369019269022702000133346910509342860165897191626958552481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2a6b9a88c9ce8c53
  have hBridge3 : q11EdgeS003G020082P07AtanDown = N3.frac (217550211) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (217550211 : Int) * (217550211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47328094306144521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P07AtanDown ^ 2) = (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) := pow_two q11EdgeS003G020082P07AtanDown
  have hBridge10 : (q11EdgeS003G020082P07AtanDown ^ 2) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5017369330369019269022702000133346910509342860165897191626958552481 : Int) * (47328094306144521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (237462528836462128978031885751024297071761192808873073829915283571805137950149106601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P07AtanP4 * (q11EdgeS003G020082P07AtanDown ^ 2)) = N3.frac (237462528836462128978031885751024297071761192808873073829915283571805137950149106601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (237462528836462128978031885751024297071761192808873073829915283571805137950149106601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (237462528836462128978031885751024297071761192808873073829915283571805137950149106601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P07AtanP4 * (q11EdgeS003G020082P07AtanDown ^ 2)) = q11EdgeS003G020082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P07AtanDown ^ 2) 4 q11EdgeS003G020082P07AtanP4 q11EdgeS003G020082P07AtanP5 q11EdgeS003G020082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2944e8b34c451ba0 : q11EdgeS003G020082P07AtanP6 = N3.frac (11238648958947642413799802834441529714070297165206501871152262290380099278257077294315468612941083121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G020082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P07AtanP6_exact : (q11EdgeS003G020082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G020082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G020082P07AtanP6 = N3.frac (11238648958947642413799802834441529714070297165206501871152262290380099278257077294315468612941083121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2944e8b34c451ba0
  have hBridge2 : q11EdgeS003G020082P07AtanP5 = N3.frac (237462528836462128978031885751024297071761192808873073829915283571805137950149106601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e7cdf552412f238
  have hBridge3 : q11EdgeS003G020082P07AtanDown = N3.frac (217550211) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (217550211 : Int) * (217550211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47328094306144521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P07AtanDown ^ 2) = (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanDown) := pow_two q11EdgeS003G020082P07AtanDown
  have hBridge10 : (q11EdgeS003G020082P07AtanDown ^ 2) = N3.frac (47328094306144521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (237462528836462128978031885751024297071761192808873073829915283571805137950149106601 : Int) * (47328094306144521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11238648958947642413799802834441529714070297165206501871152262290380099278257077294315468612941083121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P07AtanP5 * (q11EdgeS003G020082P07AtanDown ^ 2)) = N3.frac (11238648958947642413799802834441529714070297165206501871152262290380099278257077294315468612941083121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11238648958947642413799802834441529714070297165206501871152262290380099278257077294315468612941083121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11238648958947642413799802834441529714070297165206501871152262290380099278257077294315468612941083121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P07AtanP5 * (q11EdgeS003G020082P07AtanDown ^ 2)) = q11EdgeS003G020082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P07AtanDown ^ 2) 5 q11EdgeS003G020082P07AtanP5 q11EdgeS003G020082P07AtanP6 q11EdgeS003G020082P07AtanP5_exact hBridge19
def q11EdgeS003G020082P07AtanSeries : QI := ⟨((3399080919973253211437896264800553878830918671249456200199351353057979513561006565106351361083507148618106825940557411925576219056372355629862222797832124461 : Rat) / (5005 * 2 ^ 520)), ((3399080935597604705769437382865448013945716033403817152565504220815576338647179817372525658970638976744507636883132280691263022416751732832791762683222624211 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G020082P07AtanShifted : QI := ⟨((401680544551998721426036902822692827567922403762464885295709922841772591943675998768321129921061791971156768061338465305398237608316647249230279425522258298448231397248802461 : Rat) / (477313995361328125 * 2 ^ 520)), ((401680544553488775702378327135953725753518794568811467136682792385322591218798208590545729561983613600585613639766080939975707895818434537102472293738198039776655184518111587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G020082P07AtanPositive : QI := ⟨((2171805341942121994294618187071312769460862629201402594850848577244968203690613086143743820182448314342378478137773151772271982710818464952575724592774573531721669230164778653 : Rat) / (477313995361328125 * 2 ^ 520)), ((2171805341943612048579151271380833762676167027224060243570243593508740972601417232614628994648872834045402707122246342560119546925349471318148483645496591469166047657726501219 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G020082P07AtanValue : QI := ⟨((182191798413 : Rat) / 137438953472), ((728767193653 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_08303fe6fa55b52a : q11EdgeS003G020082P07AtanSeries.lo = N3.frac (3399080919973253211437896264800553878830918671249456200199351353057979513561006565106351361083507148618106825940557411925576219056372355629862222797832124461) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b2a3ec49e77c3fc : q11EdgeS003G020082P07AtanSeries.hi = N3.frac (3399080935597604705769437382865448013945716033403817152565504220815576338647179817372525658970638976744507636883132280691263022416751732832791762683222624211) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P07AtanSeries_exact : atser q11EdgeS003G020082P07AtanRatio = q11EdgeS003G020082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G020082P07AtanRatio q11EdgeS003G020082P07AtanDown q11EdgeS003G020082P07AtanUp q11EdgeS003G020082P07AtanH0 q11EdgeS003G020082P07AtanP6 q11EdgeS003G020082P07AtanSeries
    q11EdgeS003G020082P07AtanDown_exact q11EdgeS003G020082P07AtanUp_exact q11EdgeS003G020082P07AtanH0_exact q11EdgeS003G020082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P07AtanDown = N3.frac (217550211) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G020082P07AtanUp = N3.frac (54387553) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G020082P07AtanH0 = N3.frac (994166190089961641417873538366603291635795071859257338786738872909980627354111126290561836412425120919923050356027827943397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7b1180fbef9b0472
  have hBridge7 : q11EdgeS003G020082P07AtanP6 = N3.frac (11238648958947642413799802834441529714070297165206501871152262290380099278257077294315468612941083121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2944e8b34c451ba0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (217550211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217550211 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G020082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (217550211 : Int) * (994166190089961641417873538366603291635795071859257338786738872909980627354111126290561836412425120919923050356027827943397 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (216281064423137264072364727442971141448661753035741596356353525803468469486799247241959374820070568077829773708717479090957713406767 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanH0) = N3.frac (216281064423137264072364727442971141448661753035741596356353525803468469486799247241959374820070568077829773708717479090957713406767) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (217550211 : Int) * (11238648958947642413799802834441529714070297165206501871152262290380099278257077294315468612941083121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2444970452373989945074696418391152856458762817123376340641069474399533868185774877621639297309209963542088531 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanP6) = N3.frac (2444970452373989945074696418391152856458762817123376340641069474399533868185774877621639297309209963542088531) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2444970452373989945074696418391152856458762817123376340641069474399533868185774877621639297309209963542088531 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2444970452373989945074696418391152856458762817123376340641069474399533868185774877621639297309209963542088531 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanP6) / (13 : Rat)) = N3.frac (2444970452373989945074696418391152856458762817123376340641069474399533868185774877621639297309209963542088531) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((216281064423137264072364727442971141448661753035741596356353525803468469486799247241959374820070568077829773708717479090957713406767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2444970452373989945074696418391152856458762817123376340641069474399533868185774877621639297309209963542088531 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (3399080919973253211437896264800553878830918671249456200199351353057979513561006565106351361083507148618106825940557411925576219056372355629862222797832124461 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanH0) - ((q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanP6) / (13 : Rat))) = N3.frac (3399080919973253211437896264800553878830918671249456200199351353057979513561006565106351361083507148618106825940557411925576219056372355629862222797832124461) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((216281064423137264072364727442971141448661753035741596356353525803468469486799247241959374820070568077829773708717479090957713406767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2444970452373989945074696418391152856458762817123376340641069474399533868185774877621639297309209963542088531 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (3399080919973253211437896264800553878830918673132083448527323610765495755722194264579598730268506930911730321228198490428622874825034614557953894725240293331 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanH0) + ((q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanP6) / (13 : Rat))) = N3.frac (3399080919973253211437896264800553878830918673132083448527323610765495755722194264579598730268506930911730321228198490428622874825034614557953894725240293331) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((54387553 : Int) * 1099511627776 - (217550211 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G020082P07AtanUp - q11EdgeS003G020082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((3399080919973253211437896264800553878830918673132083448527323610765495755722194264579598730268506930911730321228198490428622874825034614557953894725240293331 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (3399080935597604705769437382865448013945716033403817152565504220815576338647179817372525658970638976744507636883132280691263022416751732832791762683222624211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanH0) + ((q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G020082P07AtanUp - q11EdgeS003G020082P07AtanDown)) = N3.frac (3399080935597604705769437382865448013945716033403817152565504220815576338647179817372525658970638976744507636883132280691263022416751732832791762683222624211) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G020082P07AtanSeries.lo = N3.frac (3399080919973253211437896264800553878830918671249456200199351353057979513561006565106351361083507148618106825940557411925576219056372355629862222797832124461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08303fe6fa55b52a
  have hBridge52 : q11EdgeS003G020082P07AtanSeries.hi = N3.frac (3399080935597604705769437382865448013945716033403817152565504220815576338647179817372525658970638976744507636883132280691263022416751732832791762683222624211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b2a3ec49e77c3fc
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (3399080919973253211437896264800553878830918671249456200199351353057979513561006565106351361083507148618106825940557411925576219056372355629862222797832124461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (3399080919973253211437896264800553878830918671249456200199351353057979513561006565106351361083507148618106825940557411925576219056372355629862222797832124461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanH0) - ((q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanP6) / (13 : Rat))) = q11EdgeS003G020082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (3399080935597604705769437382865448013945716033403817152565504220815576338647179817372525658970638976744507636883132280691263022416751732832791762683222624211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (3399080935597604705769437382865448013945716033403817152565504220815576338647179817372525658970638976744507636883132280691263022416751732832791762683222624211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanH0) + ((q11EdgeS003G020082P07AtanDown * q11EdgeS003G020082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G020082P07AtanUp - q11EdgeS003G020082P07AtanDown)) = q11EdgeS003G020082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_edb758c8866f07ff : q11EdgeS003G020082P07AtanShifted.lo = N3.frac (401680544551998721426036902822692827567922403762464885295709922841772591943675998768321129921061791971156768061338465305398237608316647249230279425522258298448231397248802461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b48ac3e750a35c35 : q11EdgeS003G020082P07AtanShifted.hi = N3.frac (401680544553488775702378327135953725753518794568811467136682792385322591218798208590545729561983613600585613639766080939975707895818434537102472293738198039776655184518111587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P07AtanShifted_exact : atanS q11EdgeS003G020082P07AtanReduced = q11EdgeS003G020082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G020082P07AtanReduced q11EdgeS003G020082P07AtanRatio q11EdgeS003G020082P07AtanIndex q11EdgeS003G020082P07AtanSeries q11EdgeS003G020082P07AtanShifted
    q11EdgeS003G020082P07AtanIndex_exact q11EdgeS003G020082P07AtanRatio_exact q11EdgeS003G020082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G020082P07AtanSeries.lo = N3.frac (3399080919973253211437896264800553878830918671249456200199351353057979513561006565106351361083507148618106825940557411925576219056372355629862222797832124461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08303fe6fa55b52a
  have hBridge9 : q11EdgeS003G020082P07AtanSeries.hi = N3.frac (3399080935597604705769437382865448013945716033403817152565504220815576338647179817372525658970638976744507636883132280691263022416751732832791762683222624211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b2a3ec49e77c3fc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (3399080919973253211437896264800553878830918671249456200199351353057979513561006565106351361083507148618106825940557411925576219056372355629862222797832124461 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (401680544551998721426036902822692827567922403762464885295709922841772591943675998768321129921061791971156768061338465305398237608316647249230279425522258298448231397248802461 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G020082P07AtanSeries.lo) = N3.frac (401680544551998721426036902822692827567922403762464885295709922841772591943675998768321129921061791971156768061338465305398237608316647249230279425522258298448231397248802461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (3399080935597604705769437382865448013945716033403817152565504220815576338647179817372525658970638976744507636883132280691263022416751732832791762683222624211 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (401680544553488775702378327135953725753518794568811467136682792385322591218798208590545729561983613600585613639766080939975707895818434537102472293738198039776655184518111587 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G020082P07AtanSeries.hi) = N3.frac (401680544553488775702378327135953725753518794568811467136682792385322591218798208590545729561983613600585613639766080939975707895818434537102472293738198039776655184518111587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G020082P07AtanShifted.lo = N3.frac (401680544551998721426036902822692827567922403762464885295709922841772591943675998768321129921061791971156768061338465305398237608316647249230279425522258298448231397248802461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edb758c8866f07ff
  have hBridge21 : q11EdgeS003G020082P07AtanShifted.hi = N3.frac (401680544553488775702378327135953725753518794568811467136682792385322591218798208590545729561983613600585613639766080939975707895818434537102472293738198039776655184518111587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b48ac3e750a35c35
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (401680544551998721426036902822692827567922403762464885295709922841772591943675998768321129921061791971156768061338465305398237608316647249230279425522258298448231397248802461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (401680544551998721426036902822692827567922403762464885295709922841772591943675998768321129921061791971156768061338465305398237608316647249230279425522258298448231397248802461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G020082P07AtanSeries.lo) = q11EdgeS003G020082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (401680544553488775702378327135953725753518794568811467136682792385322591218798208590545729561983613600585613639766080939975707895818434537102472293738198039776655184518111587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (401680544553488775702378327135953725753518794568811467136682792385322591218798208590545729561983613600585613639766080939975707895818434537102472293738198039776655184518111587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G020082P07AtanSeries.hi) = q11EdgeS003G020082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G020082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b33b3c3f1b907661 : q11EdgeS003G020082P07AtanPositive.lo = N3.frac (2171805341942121994294618187071312769460862629201402594850848577244968203690613086143743820182448314342378478137773151772271982710818464952575724592774573531721669230164778653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e6387940f92c82b : q11EdgeS003G020082P07AtanPositive.hi = N3.frac (2171805341943612048579151271380833762676167027224060243570243593508740972601417232614628994648872834045402707122246342560119546925349471318148483645496591469166047657726501219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P07AtanPositive_exact : atanP q11EdgeS003G020082P07AtanMagnitude = q11EdgeS003G020082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G020082P07AtanMagnitude q11EdgeS003G020082P07AtanReduced q11EdgeS003G020082P07AtanShifted q11EdgeS003G020082P07AtanPositive
    q11EdgeS003G020082P07AtanReduced_exact q11EdgeS003G020082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P07AtanMagnitude = N3.frac (196458313274000692643) (49155881215625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49155881215625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49155881215624999999 rfl
  have hInt7 : (1 : Int) * 49155881215625000000 < (196458313274000692643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147302432058375692642 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G020082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G020082P07AtanShifted.lo = N3.frac (401680544551998721426036902822692827567922403762464885295709922841772591943675998768321129921061791971156768061338465305398237608316647249230279425522258298448231397248802461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edb758c8866f07ff
  have hBridge24 : q11EdgeS003G020082P07AtanShifted.hi = N3.frac (401680544553488775702378327135953725753518794568811467136682792385322591218798208590545729561983613600585613639766080939975707895818434537102472293738198039776655184518111587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b48ac3e750a35c35
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (401680544553488775702378327135953725753518794568811467136682792385322591218798208590545729561983613600585613639766080939975707895818434537102472293738198039776655184518111587 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2171805341942121994294618187071312769460862629201402594850848577244968203690613086143743820182448314342378478137773151772271982710818464952575724592774573531721669230164778653 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082P07AtanShifted.hi) = N3.frac (2171805341942121994294618187071312769460862629201402594850848577244968203690613086143743820182448314342378478137773151772271982710818464952575724592774573531721669230164778653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (401680544551998721426036902822692827567922403762464885295709922841772591943675998768321129921061791971156768061338465305398237608316647249230279425522258298448231397248802461 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2171805341943612048579151271380833762676167027224060243570243593508740972601417232614628994648872834045402707122246342560119546925349471318148483645496591469166047657726501219 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082P07AtanShifted.lo) = N3.frac (2171805341943612048579151271380833762676167027224060243570243593508740972601417232614628994648872834045402707122246342560119546925349471318148483645496591469166047657726501219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G020082P07AtanPositive.lo = N3.frac (2171805341942121994294618187071312769460862629201402594850848577244968203690613086143743820182448314342378478137773151772271982710818464952575724592774573531721669230164778653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b33b3c3f1b907661
  have hBridge46 : q11EdgeS003G020082P07AtanPositive.hi = N3.frac (2171805341943612048579151271380833762676167027224060243570243593508740972601417232614628994648872834045402707122246342560119546925349471318148483645496591469166047657726501219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e6387940f92c82b
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2171805341942121994294618187071312769460862629201402594850848577244968203690613086143743820182448314342378478137773151772271982710818464952575724592774573531721669230164778653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2171805341942121994294618187071312769460862629201402594850848577244968203690613086143743820182448314342378478137773151772271982710818464952575724592774573531721669230164778653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082P07AtanShifted.hi) = q11EdgeS003G020082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2171805341943612048579151271380833762676167027224060243570243593508740972601417232614628994648872834045402707122246342560119546925349471318148483645496591469166047657726501219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2171805341943612048579151271380833762676167027224060243570243593508740972601417232614628994648872834045402707122246342560119546925349471318148483645496591469166047657726501219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082P07AtanShifted.lo) = q11EdgeS003G020082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G020082P07AtanValue_exact : atanI q11EdgeS003G020082P07AtanArgument = q11EdgeS003G020082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G020082P07AtanArgument q11EdgeS003G020082P07AtanMagnitude q11EdgeS003G020082P07AtanPositive q11EdgeS003G020082P07AtanValue
    q11EdgeS003G020082P07AtanMagnitude_exact q11EdgeS003G020082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P07AtanArgument = N3.frac (196458313274000692643) (49155881215625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49155881215625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49155881215624999999 rfl
  have hInt7 : (0 : Int) * 49155881215625000000 ≤ (196458313274000692643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196458313274000692643 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G020082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082P07AtanPositive.lo = N3.frac (2171805341942121994294618187071312769460862629201402594850848577244968203690613086143743820182448314342378478137773151772271982710818464952575724592774573531721669230164778653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b33b3c3f1b907661
  have hBridge10 : q11EdgeS003G020082P07AtanPositive.hi = N3.frac (2171805341943612048579151271380833762676167027224060243570243593508740972601417232614628994648872834045402707122246342560119546925349471318148483645496591469166047657726501219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e6387940f92c82b
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1457534387304 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2171805341942121994294618187071312769460862629201402594850848577244968203690613086143743820182448314342378478137773151772271982710818464952575724592774573531721669230164778653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1065931016391832573440889800009395733503748540045389216381855035324374937965027820823181303213438684919764632584126390577399197287841755372539138116504555030328577462766665728 rfl
  have hInt13 : (2171805341942121994294618187071312769460862629201402594850848577244968203690613086143743820182448314342378478137773151772271982710818464952575724592774573531721669230164778653 : Int) * 1099511627776 < ((1457534387304 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 572400982860186432500711643252817642180680803999164710754532294407740027135511793895895377995676345734254152821717424962714039613373883850651789941978132969671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G020082P07AtanPositive.lo) = N3.frac (1457534387304) 1099511627776 := root129_rdn_cert (1457534387304 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1457534387306 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2171805341943612048579151271380833762676167027224060243570243593508740972601417232614628994648872834045402707122246342560119546925349471318148483645496591469166047657726501219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1065931029001388156786560621750773063043426269039651483368258629693213612197772175268280539315477774951223280157165783912959641820948148771173956092960533379257458715938258943 rfl
  have hInt17 : (2171805341943612048579151271380833762676167027224060243570243593508740972601417232614628994648872834045402707122246342560119546925349471318148483645496591469166047657726501219 : Int) * 1099511627776 ≤ (1457534387306 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 572400970250630849155040821511440312641003075004902443768128700038901352902767439450796141893637255702795505248678031627153595080267490452016971965522154620742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G020082P07AtanPositive.hi) = N3.frac (1457534387306) 1099511627776 := root129_rup_cert (1457534387306 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G020082P07AtanValue.lo = N3.frac (182191798413) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G020082P07AtanValue.hi = N3.frac (728767193653) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1457534387304 : Int) * 137438953472 = (182191798413 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G020082P07AtanPositive.lo) = q11EdgeS003G020082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1457534387306 : Int) * 549755813888 = (728767193653 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G020082P07AtanPositive.hi) = q11EdgeS003G020082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G020082P07 : EV := ⟨⟨((-72533303195 : Rat) / 137438953472), ((-580266425557 : Rat) / 1099511627776)⟩, ⟨((529211875413 : Rat) / 2199023255552), ((66151484427 : Rat) / 274877906944)⟩, ⟨((182191798413 : Rat) / 137438953472), ((728767193653 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G020082P07AtU_exact : edge q11EdgeS003G020082P07U q11EdgeS003G020082Y = q11EdgeS003G020082P07 := by
  refine q11Edge082_exact q11EdgeS003G020082P07U q11EdgeS003G020082Y q11EdgeS003G020082P07LogArgument q11EdgeS003G020082P07AtanArgument q11EdgeS003G020082P07LogValue q11EdgeS003G020082P07AtanValue q11EdgeS003G020082P07
    q11EdgeS003G020082P07LogArgument_exact q11EdgeS003G020082P07AtanArgument_exact q11EdgeS003G020082P07LogValue_exact q11EdgeS003G020082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P07U = N3.frac (196458313274000692643) (159198899565557800625) := rfl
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
  have hInt17 : 0 < (159198899565557800625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159198899565557800624 rfl
  have hInt18 : (0 : Int) * 159198899565557800625 ≤ (196458313274000692643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196458313274000692643 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G020082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254718239304892481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254718239304892480 rfl
  have hInt22 : (0 : Int) * 254718239304892481 ≤ (78649409945000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78649409945000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G020082P07LogValue.lo = N3.frac (529211875413) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G020082P07LogValue.hi = N3.frac (66151484427) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (529211875413 : Int) * (2199023255552 : Int) = (529211875413 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P07LogValue.lo) = N3.frac (529211875413) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (66151484427 : Int) * (274877906944 : Int) = (66151484427 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P07LogValue.hi) = N3.frac (66151484427) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G020082P07AtanValue.lo = N3.frac (182191798413) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G020082P07AtanValue.hi = N3.frac (728767193653) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((529211875413 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1669811380139 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1669811380139) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (159198899565557800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (350082082402948793181216440320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (196458313274000692643 : Int) * (-1669811380139 : Int) * (350082082402948793181216440320000 : Int) = (-328048327227839120248249773617377 : Int) * 159198899565557800625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P07LogValue.lo) - (1 : Rat))) = N3.frac (-328048327227839120248249773617377) (350082082402948793181216440320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (547003253754607489345650688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (78649409945000000 : Int) * (182191798413 : Int) * (547003253754607489345650688 : Int) = (223894960031263084645078125 : Int) * 254718239304892481 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G020082Y * q11EdgeS003G020082P07AtanValue.lo) = N3.frac (223894960031263084645078125) (547003253754607489345650688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (350082082402948793181216440320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (547003253754607489345650688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (350082082402948793181216440320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-328048327227839120248249773617377 : Int) * 547003253754607489345650688 + (223894960031263084645078125 : Int) * 350082082402948793181216440320000) * (350082082402948793181216440320000 : Int) = (-184755552807830746075399773617377 : Int) * 350082082402948793181216440320000 * 547003253754607489345650688 := rfl
  have hBridge57 : ((q11EdgeS003G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P07AtanValue.lo)) = N3.frac (-184755552807830746075399773617377) (350082082402948793181216440320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((66151484427 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-208726422517 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P07LogValue.hi) - (1 : Rat)) = N3.frac (-208726422517) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (159198899565557800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43760260300368599147652055040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (196458313274000692643 : Int) * (-208726422517 : Int) * (43760260300368599147652055040000 : Int) = (-41006040903406218163553471442431 : Int) * 159198899565557800625 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P07LogValue.hi) - (1 : Rat))) = N3.frac (-41006040903406218163553471442431) (43760260300368599147652055040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2188013015018429957382602752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (78649409945000000 : Int) * (728767193653 : Int) * (2188013015018429957382602752 : Int) = (895579840126281235610703125 : Int) * 254718239304892481 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G020082Y * q11EdgeS003G020082P07AtanValue.hi) = N3.frac (895579840126281235610703125) (2188013015018429957382602752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43760260300368599147652055040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2188013015018429957382602752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43760260300368599147652055040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-41006040903406218163553471442431 : Int) * 2188013015018429957382602752 + (895579840126281235610703125 : Int) * 43760260300368599147652055040000) * (43760260300368599147652055040000 : Int) = (-23094444100880593451339408942431 : Int) * 43760260300368599147652055040000 * 2188013015018429957382602752 := rfl
  have hBridge77 : ((q11EdgeS003G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P07AtanValue.hi)) = N3.frac (-23094444100880593451339408942431) (43760260300368599147652055040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (350082082402948793181216440320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-580266425560 : Int) * 350082082402948793181216440320000 ≤ (-184755552807830746075399773617377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167760886116836437209377509736448 rfl
  have hInt80 : (-184755552807830746075399773617377 : Int) * 1099511627776 < ((-580266425560 : Int)+1) * 350082082402948793181216440320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182321196286112355971838930583551 rfl
  have hBridge81 : (rdn ((q11EdgeS003G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P07AtanValue.lo))) = N3.frac (-580266425560) 1099511627776 := root129_rdn_cert (-580266425560 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43760260300368599147652055040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-580266425557 : Int)-1) * 43760260300368599147652055040000 < (-23094444100880593451339408942431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41476396580704072603839227756543 rfl
  have hInt84 : (-23094444100880593451339408942431 : Int) * 1099511627776 ≤ (-580266425557 : Int) * 43760260300368599147652055040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2283863719664526543812827283456 rfl
  have hBridge85 : (rup ((q11EdgeS003G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P07AtanValue.hi))) = N3.frac (-580266425557) 1099511627776 := root129_rup_cert (-580266425557 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G020082P07.g.lo = N3.frac (-72533303195) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-580266425560 : Int) * 137438953472 = (-72533303195 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P07AtanValue.lo))) = q11EdgeS003G020082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G020082P07.g.hi = N3.frac (-580266425557) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-580266425557 : Int) * 1099511627776 = (-580266425557 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P07AtanValue.hi))) = q11EdgeS003G020082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G020082P07.l.lo = N3.frac (529211875413) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (529211875413 : Int) * 2199023255552 = (529211875413 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P07LogValue.lo) = q11EdgeS003G020082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G020082P07.l.hi = N3.frac (66151484427) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (66151484427 : Int) * 274877906944 = (66151484427 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P07LogValue.hi) = q11EdgeS003G020082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G020082P07.a.lo = N3.frac (182191798413) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (182191798413 : Int) * 137438953472 = (182191798413 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G020082P07AtanValue.lo = q11EdgeS003G020082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G020082P07.a.hi = N3.frac (728767193653) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (728767193653 : Int) * 549755813888 = (728767193653 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G020082P07AtanValue.hi = q11EdgeS003G020082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G020082P07_exact : edge (q11EdgeS003G020082X - pinnedEdge 7) q11EdgeS003G020082Y = q11EdgeS003G020082P07 := by
  rw [q11EdgeS003G020082P07U_exact]
  exact q11EdgeS003G020082P07AtU_exact

end Li2Lean.P0.Q11Data
end
