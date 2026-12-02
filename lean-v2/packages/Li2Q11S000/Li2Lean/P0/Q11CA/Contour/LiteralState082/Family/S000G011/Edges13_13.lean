/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G011.Coordinates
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
def q11EdgeS000G011082F04U : Rat := ((8633423036003266236269 : Rat) / 1250097254127377405000)
def q11EdgeS000G011082F04LogArgument : Rat := ((74536630831553579706842242253667364931040361 : Rat) / 1562743144776808804440516743304534025000000)
def q11EdgeS000G011082F04AtanArgument : Rat := ((8633423036003266236269 : Rat) / 25249019025000000000)
theorem q11EdgeS000G011082F04U_exact : q11EdgeS000G011082X + frequencyEdge 4 = q11EdgeS000G011082F04U := by
  have hBridge1 : q11EdgeS000G011082X = N3.frac (3007985392430067913769) (1250097254127377405000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007985392430067913769 : Int) * 2 + (9 : Int) * 1250097254127377405000) * (1250097254127377405000 : Int) = (8633423036003266236269 : Int) * 1250097254127377405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G011082X + frequencyEdge 4) = N3.frac (8633423036003266236269) (1250097254127377405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G011082F04U = N3.frac (8633423036003266236269) (1250097254127377405000) := rfl
  have hInt9 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8633423036003266236269 : Int) * 1250097254127377405000 = (8633423036003266236269 : Int) * 1250097254127377405000 := rfl
  have hBridge12 : (q11EdgeS000G011082X + frequencyEdge 4) = q11EdgeS000G011082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G011082F04LogArgument_exact : q11EdgeS000G011082F04U ^ 2 + q11EdgeS000G011082Y ^ 2 = q11EdgeS000G011082F04LogArgument := by
  have hBridge1 : q11EdgeS000G011082F04U = N3.frac (8633423036003266236269) (1250097254127377405000) := rfl
  have hInt2 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8633423036003266236269 : Int) * (8633423036003266236269 : Int) * (1562743144776808804440516743304534025000000 : Int) = (74535993318591854894891617253667364931040361 : Int) * 1250097254127377405000 * 1250097254127377405000 := rfl
  have hBridge6 : (q11EdgeS000G011082F04U * q11EdgeS000G011082F04U) = N3.frac (74535993318591854894891617253667364931040361) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F04U ^ 2) = (q11EdgeS000G011082F04U * q11EdgeS000G011082F04U) := pow_two q11EdgeS000G011082F04U
  have hBridge8 : (q11EdgeS000G011082F04U ^ 2) = N3.frac (74535993318591854894891617253667364931040361) (1562743144776808804440516743304534025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
  have hInt10 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62509725791072352177620669732181361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5049803805000000 : Int) * (5049803805000000 : Int) * (62509725791072352177620669732181361 : Int) = (25500518468992478025000000000000 : Int) * 250019450825475481 * 250019450825475481 := rfl
  have hBridge14 : (q11EdgeS000G011082Y * q11EdgeS000G011082Y) = N3.frac (25500518468992478025000000000000) (62509725791072352177620669732181361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G011082Y ^ 2) = (q11EdgeS000G011082Y * q11EdgeS000G011082Y) := pow_two q11EdgeS000G011082Y
  have hBridge16 : (q11EdgeS000G011082Y ^ 2) = N3.frac (25500518468992478025000000000000) (62509725791072352177620669732181361) := hBridge15.trans hBridge14
  have hInt17 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62509725791072352177620669732181361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((74535993318591854894891617253667364931040361 : Int) * 62509725791072352177620669732181361 + (25500518468992478025000000000000 : Int) * 1562743144776808804440516743304534025000000) * (1562743144776808804440516743304534025000000 : Int) = (74536630831553579706842242253667364931040361 : Int) * 1562743144776808804440516743304534025000000 * 62509725791072352177620669732181361 := rfl
  have hBridge21 : ((q11EdgeS000G011082F04U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = N3.frac (74536630831553579706842242253667364931040361) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G011082F04LogArgument = N3.frac (74536630831553579706842242253667364931040361) (1562743144776808804440516743304534025000000) := rfl
  have hInt23 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74536630831553579706842242253667364931040361 : Int) * 1562743144776808804440516743304534025000000 = (74536630831553579706842242253667364931040361 : Int) * 1562743144776808804440516743304534025000000 := rfl
  have hBridge26 : ((q11EdgeS000G011082F04U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = q11EdgeS000G011082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G011082F04AtanArgument_exact : q11EdgeS000G011082F04U / q11EdgeS000G011082Y = q11EdgeS000G011082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G011082F04U = N3.frac (8633423036003266236269) (1250097254127377405000) := rfl
  have hBridge2 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5049803805000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8633423036003266236269 : Int) * 250019450825475481 * (25249019025000000000 : Int) = (8633423036003266236269 : Int) * 1250097254127377405000 * (5049803805000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G011082F04U / q11EdgeS000G011082Y) = N3.frac (8633423036003266236269) (25249019025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G011082F04AtanArgument = N3.frac (8633423036003266236269) (25249019025000000000) := rfl
  have hInt10 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8633423036003266236269 : Int) * 25249019025000000000 = (8633423036003266236269 : Int) * 25249019025000000000 := rfl
  have hBridge13 : (q11EdgeS000G011082F04U / q11EdgeS000G011082Y) = q11EdgeS000G011082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G011082F04LogK : Int := 6
def q11EdgeS000G011082F04LogDown : Rat := ((409705706079 : Rat) / 549755813888)
def q11EdgeS000G011082F04LogUp : Rat := ((819411412159 : Rat) / 1099511627776)
def q11EdgeS000G011082F04LogY : Rat := ((-140050107809 : Rat) / 959461519967)
theorem q11EdgeS000G011082F04LogK_exact : logRed q11EdgeS000G011082F04LogArgument = q11EdgeS000G011082F04LogK := by
  have hBridge1 : q11EdgeS000G011082F04LogArgument = N3.frac (74536630831553579706842242253667364931040361) (1562743144776808804440516743304534025000000) := rfl
  have hInt2 : (1562743144776808804440516743304534025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (242096254334441384588311382787057008793241 : Int) * 74536630831553579706842242253667364931040361 + (-11547028182680241857929233696714893989945971 : Int) * 1562743144776808804440516743304534025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G011082F04LogArgument.num = (74536630831553579706842242253667364931040361 : Int) ∧ q11EdgeS000G011082F04LogArgument.den = (1562743144776808804440516743304534025000000 : Nat) := N3.canonical hInt2 (242096254334441384588311382787057008793241) (-11547028182680241857929233696714893989945971) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 74536630831553579706842242253667364931040361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74536630831553579706842242253667364931040361 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74536630831553579706842242253667364931040361 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562743144776808804440516743304534025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562743144776808804440516743304534025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562743144776808804440516743304534025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50007780632857881742096535785745088800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74536630831553579706842242253667364931040361 : Int) * 1 * (50007780632857881742096535785745088800000000 : Int) = (74536630831553579706842242253667364931040361 : Int) * 1562743144776808804440516743304534025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G011082F04LogArgument / pow2z (5 : Int)) = N3.frac (74536630831553579706842242253667364931040361) (50007780632857881742096535785745088800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50007780632857881742096535785745088800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50007780632857881742096535785745088799999999 rfl
  have hInt41 : (4 : Int) * 50007780632857881742096535785745088800000000 < (74536630831553579706842242253667364931040361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23578769963229212152140583618021739593121082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G011082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G011082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G011082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74536630831553579706842242253667364931040361 : Int) - (Nat.log2 1562743144776808804440516743304534025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G011082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G011082F04LogDown_exact : rdn (q11EdgeS000G011082F04LogArgument / pow2z q11EdgeS000G011082F04LogK) = q11EdgeS000G011082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G011082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G011082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F04LogArgument = N3.frac (74536630831553579706842242253667364931040361) (1562743144776808804440516743304534025000000) := rfl
  have hInt10 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100015561265715763484193071571490177600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74536630831553579706842242253667364931040361 : Int) * 1 * (100015561265715763484193071571490177600000000 : Int) = (74536630831553579706842242253667364931040361 : Int) * 1562743144776808804440516743304534025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F04LogArgument / pow2z q11EdgeS000G011082F04LogK) = N3.frac (74536630831553579706842242253667364931040361) (100015561265715763484193071571490177600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100015561265715763484193071571490177600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819411412158 : Int) * 100015561265715763484193071571490177600000000 ≤ (74536630831553579706842242253667364931040361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25145259206099577653200441334586051464667136 rfl
  have hInt18 : (74536630831553579706842242253667364931040361 : Int) * 1099511627776 < ((819411412158 : Int)+1) * 100015561265715763484193071571490177600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74870302059616185830992630236904126135332863 rfl
  have hBridge19 : (rdn (q11EdgeS000G011082F04LogArgument / pow2z q11EdgeS000G011082F04LogK)) = N3.frac (819411412158) 1099511627776 := root129_rdn_cert (819411412158 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082F04LogDown = N3.frac (409705706079) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819411412158 : Int) * 549755813888 = (409705706079 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G011082F04LogArgument / pow2z q11EdgeS000G011082F04LogK)) = q11EdgeS000G011082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082F04LogUp_exact : rup (q11EdgeS000G011082F04LogArgument / pow2z q11EdgeS000G011082F04LogK) = q11EdgeS000G011082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G011082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G011082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F04LogArgument = N3.frac (74536630831553579706842242253667364931040361) (1562743144776808804440516743304534025000000) := rfl
  have hInt10 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100015561265715763484193071571490177600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74536630831553579706842242253667364931040361 : Int) * 1 * (100015561265715763484193071571490177600000000 : Int) = (74536630831553579706842242253667364931040361 : Int) * 1562743144776808804440516743304534025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F04LogArgument / pow2z q11EdgeS000G011082F04LogK) = N3.frac (74536630831553579706842242253667364931040361) (100015561265715763484193071571490177600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100015561265715763484193071571490177600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819411412159 : Int)-1) * 100015561265715763484193071571490177600000000 < (74536630831553579706842242253667364931040361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25145259206099577653200441334586051464667135 rfl
  have hInt18 : (74536630831553579706842242253667364931040361 : Int) * 1099511627776 ≤ (819411412159 : Int) * 100015561265715763484193071571490177600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74870302059616185830992630236904126135332864 rfl
  have hBridge19 : (rup (q11EdgeS000G011082F04LogArgument / pow2z q11EdgeS000G011082F04LogK)) = N3.frac (819411412159) 1099511627776 := root129_rup_cert (819411412159 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082F04LogUp = N3.frac (819411412159) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819411412159 : Int) * 1099511627776 = (819411412159 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G011082F04LogArgument / pow2z q11EdgeS000G011082F04LogK)) = q11EdgeS000G011082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082F04LogY_exact : logCoordinate q11EdgeS000G011082F04LogDown = q11EdgeS000G011082F04LogY := by
  have hBridge1 : q11EdgeS000G011082F04LogDown = N3.frac (409705706079) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409705706079 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140050107809 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G011082F04LogDown - (1 : Rat)) = N3.frac (-140050107809) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409705706079 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (959461519967 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G011082F04LogDown + (1 : Rat)) = N3.frac (959461519967) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140050107809 : Int) * 549755813888 * (959461519967 : Int) = (-140050107809 : Int) * 549755813888 * (959461519967 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G011082F04LogDown - (1 : Rat)) / (q11EdgeS000G011082F04LogDown + (1 : Rat))) = N3.frac (-140050107809) (959461519967) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G011082F04LogDown = ((q11EdgeS000G011082F04LogDown - (1 : Rat)) / (q11EdgeS000G011082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G011082F04LogDown = N3.frac (-140050107809) (959461519967) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G011082F04LogY = N3.frac (-140050107809) (959461519967) := rfl
  have hInt23 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140050107809 : Int) * 959461519967 = (-140050107809 : Int) * 959461519967 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G011082F04LogDown = q11EdgeS000G011082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G011082F04LogH0 : Rat := ((2307236643304063143587550869939764057249801008333494866687084794044453896451709371611492511345165706127635683598745875334252 : Rat) / 2290756120524446447113084010718833661855435038836304142849487191894799609667832372881660412284032782570613978507626337315785)
def q11EdgeS000G011082F04LogH1 : Rat := ((840241424797605551177989579110834167392160572348923989907076479419820295291455326436802817685947107 : Rat) / 2488420281119388014309245959505846157844989475090810045671363993103758159261029756760211905353405065)
def q11EdgeS000G011082F04LogH2 : Rat := ((548994585865300247582088916893403367728109134266347180884734157000992714592 : Rat) / 2703140434726260461198829198149912569691671046774089663250679766441622112585)
def q11EdgeS000G011082F04LogH3 : Rat := ((85311358955718647406166379168917890103189657455215 : Rat) / 587277660875285787320035535238183415419763788563253)
def q11EdgeS000G011082F04LogH4 : Rat := ((10302756785547058041516308 : Rat) / 91136074421441208028427811)
def q11EdgeS000G011082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082F04LogP1 : Rat := ((19614032697312522780481 : Rat) / 920566408297385939681089)
def q11EdgeS000G011082F04LogP2 : Rat := ((384710278651244757878921045262833575314591361 : Rat) / 847442512085549476652287929636628305079024225921)
def q11EdgeS000G011082F04LogP3 : Rat := ((7545719984457726466750713055090630742095614618253809033430022024641 : Rat) / 780127109589108358210340316926381693994710258809261086075232255827307969)
def q11EdgeS000G011082F04LogP4 : Rat := ((148001998499918388123404545991005070515283069473713161319743727828835459250458874415832321 : Rat) / 718158811289866670796319180232567433721497684008891788072543720953465558228291416092413248298241)
def q11EdgeS000G011082F04LogP5 : Rat := ((2902916037844998212571932521733919837444657109121138264401398279810538326474939230019151898170977248566787726401 : Rat) / 661112877496232740869576915070370465181943734151891527517889521470360637710774133587780782765954627004506198703499664449)
def q11EdgeS000G011082F04LogP6 : Rat := ((56937890083844711750942647610458222267528224057104870629527038549365821232121798692359013810466252823929953641946587705982344811178881 : Rat) / 608598307115856682103787068413126475028875653180676402879008219007638333948352402259199340393990226552694530690626047215654181859118665570904961)
theorem q11EdgeS000G011082F04LogH6_exact : hsum (q11EdgeS000G011082F04LogY ^ 2) 6 0 = q11EdgeS000G011082F04LogH6 := by
  have hBridge1 : q11EdgeS000G011082F04LogY = N3.frac (-140050107809) (959461519967) := rfl
  have hInt2 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140050107809 : Int) * (-140050107809 : Int) * (920566408297385939681089 : Int) = (19614032697312522780481 : Int) * 959461519967 * 959461519967 := rfl
  have hBridge6 : (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) = N3.frac (19614032697312522780481) (920566408297385939681089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F04LogY ^ 2) = (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) := pow_two q11EdgeS000G011082F04LogY
  have hBridge8 : (q11EdgeS000G011082F04LogY ^ 2) = N3.frac (19614032697312522780481) (920566408297385939681089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G011082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G011082F04LogH5_exact : hsum (q11EdgeS000G011082F04LogY ^ 2) 5 1 = q11EdgeS000G011082F04LogH5 := by
  have hBridge1 : q11EdgeS000G011082F04LogY = N3.frac (-140050107809) (959461519967) := rfl
  have hInt2 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140050107809 : Int) * (-140050107809 : Int) * (920566408297385939681089 : Int) = (19614032697312522780481 : Int) * 959461519967 * 959461519967 := rfl
  have hBridge6 : (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) = N3.frac (19614032697312522780481) (920566408297385939681089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F04LogY ^ 2) = (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) := pow_two q11EdgeS000G011082F04LogY
  have hBridge8 : (q11EdgeS000G011082F04LogY ^ 2) = N3.frac (19614032697312522780481) (920566408297385939681089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19614032697312522780481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 920566408297385939681089 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G011082F04LogY ^ 2) * q11EdgeS000G011082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082F04LogY ^ 2) * q11EdgeS000G011082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082F04LogY ^ 2) * q11EdgeS000G011082F04LogH6)) = q11EdgeS000G011082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F04LogY ^ 2) 5 0 q11EdgeS000G011082F04LogH6 q11EdgeS000G011082F04LogH5 q11EdgeS000G011082F04LogH6_exact hBridge32
theorem q11EdgeS000G011082F04LogH4_exact : hsum (q11EdgeS000G011082F04LogY ^ 2) 4 2 = q11EdgeS000G011082F04LogH4 := by
  have hBridge1 : q11EdgeS000G011082F04LogY = N3.frac (-140050107809) (959461519967) := rfl
  have hInt2 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140050107809 : Int) * (-140050107809 : Int) * (920566408297385939681089 : Int) = (19614032697312522780481 : Int) * 959461519967 * 959461519967 := rfl
  have hBridge6 : (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) = N3.frac (19614032697312522780481) (920566408297385939681089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F04LogY ^ 2) = (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) := pow_two q11EdgeS000G011082F04LogY
  have hBridge8 : (q11EdgeS000G011082F04LogY ^ 2) = N3.frac (19614032697312522780481) (920566408297385939681089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F04LogH4 = N3.frac (10302756785547058041516308) (91136074421441208028427811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10126230491271245336491979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19614032697312522780481 : Int) * (1 : Int) * (10126230491271245336491979 : Int) = (19614032697312522780481 : Int) * 920566408297385939681089 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G011082F04LogY ^ 2) * q11EdgeS000G011082F04LogH5) = N3.frac (19614032697312522780481) (10126230491271245336491979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10126230491271245336491979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91136074421441208028427811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10126230491271245336491979 + (19614032697312522780481 : Int) * 9) * (91136074421441208028427811 : Int) = (10302756785547058041516308 : Int) * 9 * 10126230491271245336491979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082F04LogY ^ 2) * q11EdgeS000G011082F04LogH5)) = N3.frac (10302756785547058041516308) (91136074421441208028427811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91136074421441208028427811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91136074421441208028427811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10302756785547058041516308 : Int) * 91136074421441208028427811 = (10302756785547058041516308 : Int) * 91136074421441208028427811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082F04LogY ^ 2) * q11EdgeS000G011082F04LogH5)) = q11EdgeS000G011082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F04LogY ^ 2) 4 1 q11EdgeS000G011082F04LogH5 q11EdgeS000G011082F04LogH4 q11EdgeS000G011082F04LogH5_exact hBridge32
theorem q11EdgeS000G011082F04LogH3_exact : hsum (q11EdgeS000G011082F04LogY ^ 2) 3 3 = q11EdgeS000G011082F04LogH3 := by
  have hBridge1 : q11EdgeS000G011082F04LogY = N3.frac (-140050107809) (959461519967) := rfl
  have hInt2 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140050107809 : Int) * (-140050107809 : Int) * (920566408297385939681089 : Int) = (19614032697312522780481 : Int) * 959461519967 * 959461519967 := rfl
  have hBridge6 : (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) = N3.frac (19614032697312522780481) (920566408297385939681089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F04LogY ^ 2) = (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) := pow_two q11EdgeS000G011082F04LogY
  have hBridge8 : (q11EdgeS000G011082F04LogY ^ 2) = N3.frac (19614032697312522780481) (920566408297385939681089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F04LogH3 = N3.frac (85311358955718647406166379168917890103189657455215) (587277660875285787320035535238183415419763788563253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F04LogH4 = N3.frac (10302756785547058041516308) (91136074421441208028427811) := rfl
  have hInt19 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91136074421441208028427811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83896808696469398188576505034026202202823398366179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19614032697312522780481 : Int) * (10302756785547058041516308 : Int) * (83896808696469398188576505034026202202823398366179 : Int) = (202078608464178459655696304984526842909465584148 : Int) * 920566408297385939681089 * 91136074421441208028427811 := rfl
  have hBridge23 : ((q11EdgeS000G011082F04LogY ^ 2) * q11EdgeS000G011082F04LogH4) = N3.frac (202078608464178459655696304984526842909465584148) (83896808696469398188576505034026202202823398366179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83896808696469398188576505034026202202823398366179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (587277660875285787320035535238183415419763788563253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83896808696469398188576505034026202202823398366179 + (202078608464178459655696304984526842909465584148 : Int) * 7) * (587277660875285787320035535238183415419763788563253 : Int) = (85311358955718647406166379168917890103189657455215 : Int) * 7 * 83896808696469398188576505034026202202823398366179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082F04LogY ^ 2) * q11EdgeS000G011082F04LogH4)) = N3.frac (85311358955718647406166379168917890103189657455215) (587277660875285787320035535238183415419763788563253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (587277660875285787320035535238183415419763788563253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (587277660875285787320035535238183415419763788563253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85311358955718647406166379168917890103189657455215 : Int) * 587277660875285787320035535238183415419763788563253 = (85311358955718647406166379168917890103189657455215 : Int) * 587277660875285787320035535238183415419763788563253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082F04LogY ^ 2) * q11EdgeS000G011082F04LogH4)) = q11EdgeS000G011082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F04LogY ^ 2) 3 2 q11EdgeS000G011082F04LogH4 q11EdgeS000G011082F04LogH3 q11EdgeS000G011082F04LogH4_exact hBridge32
theorem q11EdgeS000G011082F04LogH2_exact : hsum (q11EdgeS000G011082F04LogY ^ 2) 2 4 = q11EdgeS000G011082F04LogH2 := by
  have hBridge1 : q11EdgeS000G011082F04LogY = N3.frac (-140050107809) (959461519967) := rfl
  have hInt2 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140050107809 : Int) * (-140050107809 : Int) * (920566408297385939681089 : Int) = (19614032697312522780481 : Int) * 959461519967 * 959461519967 := rfl
  have hBridge6 : (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) = N3.frac (19614032697312522780481) (920566408297385939681089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F04LogY ^ 2) = (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) := pow_two q11EdgeS000G011082F04LogY
  have hBridge8 : (q11EdgeS000G011082F04LogY ^ 2) = N3.frac (19614032697312522780481) (920566408297385939681089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F04LogH2 = N3.frac (548994585865300247582088916893403367728109134266347180884734157000992714592) (2703140434726260461198829198149912569691671046774089663250679766441622112585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F04LogH3 = N3.frac (85311358955718647406166379168917890103189657455215) (587277660875285787320035535238183415419763788563253) := rfl
  have hInt19 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (587277660875285787320035535238183415419763788563253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (540628086945252092239765839629982513938334209354817932650135953288324422517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19614032697312522780481 : Int) * (85311358955718647406166379168917890103189657455215 : Int) * (540628086945252092239765839629982513938334209354817932650135953288324422517 : Int) = (1673299784009631068464615452684170757954984982305849646919640742533658415 : Int) * 920566408297385939681089 * 587277660875285787320035535238183415419763788563253 := rfl
  have hBridge23 : ((q11EdgeS000G011082F04LogY ^ 2) * q11EdgeS000G011082F04LogH3) = N3.frac (1673299784009631068464615452684170757954984982305849646919640742533658415) (540628086945252092239765839629982513938334209354817932650135953288324422517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (540628086945252092239765839629982513938334209354817932650135953288324422517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2703140434726260461198829198149912569691671046774089663250679766441622112585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 540628086945252092239765839629982513938334209354817932650135953288324422517 + (1673299784009631068464615452684170757954984982305849646919640742533658415 : Int) * 5) * (2703140434726260461198829198149912569691671046774089663250679766441622112585 : Int) = (548994585865300247582088916893403367728109134266347180884734157000992714592 : Int) * 5 * 540628086945252092239765839629982513938334209354817932650135953288324422517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082F04LogY ^ 2) * q11EdgeS000G011082F04LogH3)) = N3.frac (548994585865300247582088916893403367728109134266347180884734157000992714592) (2703140434726260461198829198149912569691671046774089663250679766441622112585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2703140434726260461198829198149912569691671046774089663250679766441622112585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2703140434726260461198829198149912569691671046774089663250679766441622112585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (548994585865300247582088916893403367728109134266347180884734157000992714592 : Int) * 2703140434726260461198829198149912569691671046774089663250679766441622112585 = (548994585865300247582088916893403367728109134266347180884734157000992714592 : Int) * 2703140434726260461198829198149912569691671046774089663250679766441622112585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082F04LogY ^ 2) * q11EdgeS000G011082F04LogH3)) = q11EdgeS000G011082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F04LogY ^ 2) 2 3 q11EdgeS000G011082F04LogH3 q11EdgeS000G011082F04LogH2 q11EdgeS000G011082F04LogH3_exact hBridge32
theorem q11EdgeS000G011082F04LogH1_exact : hsum (q11EdgeS000G011082F04LogY ^ 2) 1 5 = q11EdgeS000G011082F04LogH1 := by
  have hBridge1 : q11EdgeS000G011082F04LogY = N3.frac (-140050107809) (959461519967) := rfl
  have hInt2 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140050107809 : Int) * (-140050107809 : Int) * (920566408297385939681089 : Int) = (19614032697312522780481 : Int) * 959461519967 * 959461519967 := rfl
  have hBridge6 : (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) = N3.frac (19614032697312522780481) (920566408297385939681089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F04LogY ^ 2) = (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) := pow_two q11EdgeS000G011082F04LogY
  have hBridge8 : (q11EdgeS000G011082F04LogY ^ 2) = N3.frac (19614032697312522780481) (920566408297385939681089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F04LogH1 = N3.frac (840241424797605551177989579110834167392160572348923989907076479419820295291455326436802817685947107) (2488420281119388014309245959505846157844989475090810045671363993103758159261029756760211905353405065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F04LogH2 = N3.frac (548994585865300247582088916893403367728109134266347180884734157000992714592) (2703140434726260461198829198149912569691671046774089663250679766441622112585) := rfl
  have hInt19 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2703140434726260461198829198149912569691671046774089663250679766441622112585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2488420281119388014309245959505846157844989475090810045671363993103758159261029756760211905353405065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19614032697312522780481 : Int) * (548994585865300247582088916893403367728109134266347180884734157000992714592 : Int) * (2488420281119388014309245959505846157844989475090810045671363993103758159261029756760211905353405065 : Int) = (10767997757809546408240925942218781443830747318653974683288481718567575537778740850065515901478752 : Int) * 920566408297385939681089 * 2703140434726260461198829198149912569691671046774089663250679766441622112585 := rfl
  have hBridge23 : ((q11EdgeS000G011082F04LogY ^ 2) * q11EdgeS000G011082F04LogH2) = N3.frac (10767997757809546408240925942218781443830747318653974683288481718567575537778740850065515901478752) (2488420281119388014309245959505846157844989475090810045671363993103758159261029756760211905353405065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2488420281119388014309245959505846157844989475090810045671363993103758159261029756760211905353405065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2488420281119388014309245959505846157844989475090810045671363993103758159261029756760211905353405065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2488420281119388014309245959505846157844989475090810045671363993103758159261029756760211905353405065 + (10767997757809546408240925942218781443830747318653974683288481718567575537778740850065515901478752 : Int) * 3) * (2488420281119388014309245959505846157844989475090810045671363993103758159261029756760211905353405065 : Int) = (840241424797605551177989579110834167392160572348923989907076479419820295291455326436802817685947107 : Int) * 3 * 2488420281119388014309245959505846157844989475090810045671363993103758159261029756760211905353405065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082F04LogY ^ 2) * q11EdgeS000G011082F04LogH2)) = N3.frac (840241424797605551177989579110834167392160572348923989907076479419820295291455326436802817685947107) (2488420281119388014309245959505846157844989475090810045671363993103758159261029756760211905353405065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2488420281119388014309245959505846157844989475090810045671363993103758159261029756760211905353405065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2488420281119388014309245959505846157844989475090810045671363993103758159261029756760211905353405065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (840241424797605551177989579110834167392160572348923989907076479419820295291455326436802817685947107 : Int) * 2488420281119388014309245959505846157844989475090810045671363993103758159261029756760211905353405065 = (840241424797605551177989579110834167392160572348923989907076479419820295291455326436802817685947107 : Int) * 2488420281119388014309245959505846157844989475090810045671363993103758159261029756760211905353405065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082F04LogY ^ 2) * q11EdgeS000G011082F04LogH2)) = q11EdgeS000G011082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F04LogY ^ 2) 1 4 q11EdgeS000G011082F04LogH2 q11EdgeS000G011082F04LogH1 q11EdgeS000G011082F04LogH2_exact hBridge32
theorem q11EdgeS000G011082F04LogH0_exact : hsum (q11EdgeS000G011082F04LogY ^ 2) 0 6 = q11EdgeS000G011082F04LogH0 := by
  have hBridge1 : q11EdgeS000G011082F04LogY = N3.frac (-140050107809) (959461519967) := rfl
  have hInt2 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140050107809 : Int) * (-140050107809 : Int) * (920566408297385939681089 : Int) = (19614032697312522780481 : Int) * 959461519967 * 959461519967 := rfl
  have hBridge6 : (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) = N3.frac (19614032697312522780481) (920566408297385939681089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F04LogY ^ 2) = (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) := pow_two q11EdgeS000G011082F04LogY
  have hBridge8 : (q11EdgeS000G011082F04LogY ^ 2) = N3.frac (19614032697312522780481) (920566408297385939681089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F04LogH0 = N3.frac (2307236643304063143587550869939764057249801008333494866687084794044453896451709371611492511345165706127635683598745875334252) (2290756120524446447113084010718833661855435038836304142849487191894799609667832372881660412284032782570613978507626337315785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F04LogH1 = N3.frac (840241424797605551177989579110834167392160572348923989907076479419820295291455326436802817685947107) (2488420281119388014309245959505846157844989475090810045671363993103758159261029756760211905353405065) := rfl
  have hInt19 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2488420281119388014309245959505846157844989475090810045671363993103758159261029756760211905353405065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2290756120524446447113084010718833661855435038836304142849487191894799609667832372881660412284032782570613978507626337315785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19614032697312522780481 : Int) * (840241424797605551177989579110834167392160572348923989907076479419820295291455326436802817685947107 : Int) * (2290756120524446447113084010718833661855435038836304142849487191894799609667832372881660412284032782570613978507626337315785 : Int) = (16480522779616696474466859220930395394365969497190723837597602149654286783876998729832099061132923557021705091119538018467 : Int) * 920566408297385939681089 * 2488420281119388014309245959505846157844989475090810045671363993103758159261029756760211905353405065 := rfl
  have hBridge23 : ((q11EdgeS000G011082F04LogY ^ 2) * q11EdgeS000G011082F04LogH1) = N3.frac (16480522779616696474466859220930395394365969497190723837597602149654286783876998729832099061132923557021705091119538018467) (2290756120524446447113084010718833661855435038836304142849487191894799609667832372881660412284032782570613978507626337315785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2290756120524446447113084010718833661855435038836304142849487191894799609667832372881660412284032782570613978507626337315785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2290756120524446447113084010718833661855435038836304142849487191894799609667832372881660412284032782570613978507626337315785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2290756120524446447113084010718833661855435038836304142849487191894799609667832372881660412284032782570613978507626337315785 + (16480522779616696474466859220930395394365969497190723837597602149654286783876998729832099061132923557021705091119538018467 : Int) * 1) * (2290756120524446447113084010718833661855435038836304142849487191894799609667832372881660412284032782570613978507626337315785 : Int) = (2307236643304063143587550869939764057249801008333494866687084794044453896451709371611492511345165706127635683598745875334252 : Int) * 1 * 2290756120524446447113084010718833661855435038836304142849487191894799609667832372881660412284032782570613978507626337315785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082F04LogY ^ 2) * q11EdgeS000G011082F04LogH1)) = N3.frac (2307236643304063143587550869939764057249801008333494866687084794044453896451709371611492511345165706127635683598745875334252) (2290756120524446447113084010718833661855435038836304142849487191894799609667832372881660412284032782570613978507626337315785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2290756120524446447113084010718833661855435038836304142849487191894799609667832372881660412284032782570613978507626337315785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2290756120524446447113084010718833661855435038836304142849487191894799609667832372881660412284032782570613978507626337315785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2307236643304063143587550869939764057249801008333494866687084794044453896451709371611492511345165706127635683598745875334252 : Int) * 2290756120524446447113084010718833661855435038836304142849487191894799609667832372881660412284032782570613978507626337315785 = (2307236643304063143587550869939764057249801008333494866687084794044453896451709371611492511345165706127635683598745875334252 : Int) * 2290756120524446447113084010718833661855435038836304142849487191894799609667832372881660412284032782570613978507626337315785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082F04LogY ^ 2) * q11EdgeS000G011082F04LogH1)) = q11EdgeS000G011082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F04LogY ^ 2) 0 5 q11EdgeS000G011082F04LogH1 q11EdgeS000G011082F04LogH0 q11EdgeS000G011082F04LogH1_exact hBridge32
theorem q11EdgeS000G011082F04LogP0_exact : (q11EdgeS000G011082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G011082F04LogP0 := by
  have hBridge1 : q11EdgeS000G011082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G011082F04LogP1_exact : (q11EdgeS000G011082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G011082F04LogP1 := by
  have hBridge1 : q11EdgeS000G011082F04LogP1 = N3.frac (19614032697312522780481) (920566408297385939681089) := rfl
  have hBridge2 : q11EdgeS000G011082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082F04LogY = N3.frac (-140050107809) (959461519967) := rfl
  have hInt4 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140050107809 : Int) * (-140050107809 : Int) * (920566408297385939681089 : Int) = (19614032697312522780481 : Int) * 959461519967 * 959461519967 := rfl
  have hBridge8 : (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) = N3.frac (19614032697312522780481) (920566408297385939681089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F04LogY ^ 2) = (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) := pow_two q11EdgeS000G011082F04LogY
  have hBridge10 : (q11EdgeS000G011082F04LogY ^ 2) = N3.frac (19614032697312522780481) (920566408297385939681089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19614032697312522780481 : Int) * (920566408297385939681089 : Int) = (19614032697312522780481 : Int) * 1 * 920566408297385939681089 := rfl
  have hBridge15 : (q11EdgeS000G011082F04LogP0 * (q11EdgeS000G011082F04LogY ^ 2)) = N3.frac (19614032697312522780481) (920566408297385939681089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19614032697312522780481 : Int) * 920566408297385939681089 = (19614032697312522780481 : Int) * 920566408297385939681089 := rfl
  have hBridge19 : (q11EdgeS000G011082F04LogP0 * (q11EdgeS000G011082F04LogY ^ 2)) = q11EdgeS000G011082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F04LogY ^ 2) 0 q11EdgeS000G011082F04LogP0 q11EdgeS000G011082F04LogP1 q11EdgeS000G011082F04LogP0_exact hBridge19
theorem q11EdgeS000G011082F04LogP2_exact : (q11EdgeS000G011082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G011082F04LogP2 := by
  have hBridge1 : q11EdgeS000G011082F04LogP2 = N3.frac (384710278651244757878921045262833575314591361) (847442512085549476652287929636628305079024225921) := rfl
  have hBridge2 : q11EdgeS000G011082F04LogP1 = N3.frac (19614032697312522780481) (920566408297385939681089) := rfl
  have hBridge3 : q11EdgeS000G011082F04LogY = N3.frac (-140050107809) (959461519967) := rfl
  have hInt4 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140050107809 : Int) * (-140050107809 : Int) * (920566408297385939681089 : Int) = (19614032697312522780481 : Int) * 959461519967 * 959461519967 := rfl
  have hBridge8 : (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) = N3.frac (19614032697312522780481) (920566408297385939681089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F04LogY ^ 2) = (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) := pow_two q11EdgeS000G011082F04LogY
  have hBridge10 : (q11EdgeS000G011082F04LogY ^ 2) = N3.frac (19614032697312522780481) (920566408297385939681089) := hBridge9.trans hBridge8
  have hInt11 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (847442512085549476652287929636628305079024225921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19614032697312522780481 : Int) * (19614032697312522780481 : Int) * (847442512085549476652287929636628305079024225921 : Int) = (384710278651244757878921045262833575314591361 : Int) * 920566408297385939681089 * 920566408297385939681089 := rfl
  have hBridge15 : (q11EdgeS000G011082F04LogP1 * (q11EdgeS000G011082F04LogY ^ 2)) = N3.frac (384710278651244757878921045262833575314591361) (847442512085549476652287929636628305079024225921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (847442512085549476652287929636628305079024225921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (847442512085549476652287929636628305079024225921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (384710278651244757878921045262833575314591361 : Int) * 847442512085549476652287929636628305079024225921 = (384710278651244757878921045262833575314591361 : Int) * 847442512085549476652287929636628305079024225921 := rfl
  have hBridge19 : (q11EdgeS000G011082F04LogP1 * (q11EdgeS000G011082F04LogY ^ 2)) = q11EdgeS000G011082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F04LogY ^ 2) 1 q11EdgeS000G011082F04LogP1 q11EdgeS000G011082F04LogP2 q11EdgeS000G011082F04LogP1_exact hBridge19
theorem q11EdgeS000G011082F04LogP3_exact : (q11EdgeS000G011082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G011082F04LogP3 := by
  have hBridge1 : q11EdgeS000G011082F04LogP3 = N3.frac (7545719984457726466750713055090630742095614618253809033430022024641) (780127109589108358210340316926381693994710258809261086075232255827307969) := rfl
  have hBridge2 : q11EdgeS000G011082F04LogP2 = N3.frac (384710278651244757878921045262833575314591361) (847442512085549476652287929636628305079024225921) := rfl
  have hBridge3 : q11EdgeS000G011082F04LogY = N3.frac (-140050107809) (959461519967) := rfl
  have hInt4 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140050107809 : Int) * (-140050107809 : Int) * (920566408297385939681089 : Int) = (19614032697312522780481 : Int) * 959461519967 * 959461519967 := rfl
  have hBridge8 : (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) = N3.frac (19614032697312522780481) (920566408297385939681089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F04LogY ^ 2) = (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) := pow_two q11EdgeS000G011082F04LogY
  have hBridge10 : (q11EdgeS000G011082F04LogY ^ 2) = N3.frac (19614032697312522780481) (920566408297385939681089) := hBridge9.trans hBridge8
  have hInt11 : (847442512085549476652287929636628305079024225921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (780127109589108358210340316926381693994710258809261086075232255827307969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384710278651244757878921045262833575314591361 : Int) * (19614032697312522780481 : Int) * (780127109589108358210340316926381693994710258809261086075232255827307969 : Int) = (7545719984457726466750713055090630742095614618253809033430022024641 : Int) * 847442512085549476652287929636628305079024225921 * 920566408297385939681089 := rfl
  have hBridge15 : (q11EdgeS000G011082F04LogP2 * (q11EdgeS000G011082F04LogY ^ 2)) = N3.frac (7545719984457726466750713055090630742095614618253809033430022024641) (780127109589108358210340316926381693994710258809261086075232255827307969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (780127109589108358210340316926381693994710258809261086075232255827307969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (780127109589108358210340316926381693994710258809261086075232255827307969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7545719984457726466750713055090630742095614618253809033430022024641 : Int) * 780127109589108358210340316926381693994710258809261086075232255827307969 = (7545719984457726466750713055090630742095614618253809033430022024641 : Int) * 780127109589108358210340316926381693994710258809261086075232255827307969 := rfl
  have hBridge19 : (q11EdgeS000G011082F04LogP2 * (q11EdgeS000G011082F04LogY ^ 2)) = q11EdgeS000G011082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F04LogY ^ 2) 2 q11EdgeS000G011082F04LogP2 q11EdgeS000G011082F04LogP3 q11EdgeS000G011082F04LogP2_exact hBridge19
theorem q11EdgeS000G011082F04LogP4_exact : (q11EdgeS000G011082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G011082F04LogP4 := by
  have hBridge1 : q11EdgeS000G011082F04LogP4 = N3.frac (148001998499918388123404545991005070515283069473713161319743727828835459250458874415832321) (718158811289866670796319180232567433721497684008891788072543720953465558228291416092413248298241) := rfl
  have hBridge2 : q11EdgeS000G011082F04LogP3 = N3.frac (7545719984457726466750713055090630742095614618253809033430022024641) (780127109589108358210340316926381693994710258809261086075232255827307969) := rfl
  have hBridge3 : q11EdgeS000G011082F04LogY = N3.frac (-140050107809) (959461519967) := rfl
  have hInt4 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140050107809 : Int) * (-140050107809 : Int) * (920566408297385939681089 : Int) = (19614032697312522780481 : Int) * 959461519967 * 959461519967 := rfl
  have hBridge8 : (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) = N3.frac (19614032697312522780481) (920566408297385939681089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F04LogY ^ 2) = (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) := pow_two q11EdgeS000G011082F04LogY
  have hBridge10 : (q11EdgeS000G011082F04LogY ^ 2) = N3.frac (19614032697312522780481) (920566408297385939681089) := hBridge9.trans hBridge8
  have hInt11 : (780127109589108358210340316926381693994710258809261086075232255827307969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (718158811289866670796319180232567433721497684008891788072543720953465558228291416092413248298241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7545719984457726466750713055090630742095614618253809033430022024641 : Int) * (19614032697312522780481 : Int) * (718158811289866670796319180232567433721497684008891788072543720953465558228291416092413248298241 : Int) = (148001998499918388123404545991005070515283069473713161319743727828835459250458874415832321 : Int) * 780127109589108358210340316926381693994710258809261086075232255827307969 * 920566408297385939681089 := rfl
  have hBridge15 : (q11EdgeS000G011082F04LogP3 * (q11EdgeS000G011082F04LogY ^ 2)) = N3.frac (148001998499918388123404545991005070515283069473713161319743727828835459250458874415832321) (718158811289866670796319180232567433721497684008891788072543720953465558228291416092413248298241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (718158811289866670796319180232567433721497684008891788072543720953465558228291416092413248298241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (718158811289866670796319180232567433721497684008891788072543720953465558228291416092413248298241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (148001998499918388123404545991005070515283069473713161319743727828835459250458874415832321 : Int) * 718158811289866670796319180232567433721497684008891788072543720953465558228291416092413248298241 = (148001998499918388123404545991005070515283069473713161319743727828835459250458874415832321 : Int) * 718158811289866670796319180232567433721497684008891788072543720953465558228291416092413248298241 := rfl
  have hBridge19 : (q11EdgeS000G011082F04LogP3 * (q11EdgeS000G011082F04LogY ^ 2)) = q11EdgeS000G011082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F04LogY ^ 2) 3 q11EdgeS000G011082F04LogP3 q11EdgeS000G011082F04LogP4 q11EdgeS000G011082F04LogP3_exact hBridge19
theorem q11EdgeS000G011082F04LogP5_exact : (q11EdgeS000G011082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G011082F04LogP5 := by
  have hBridge1 : q11EdgeS000G011082F04LogP5 = N3.frac (2902916037844998212571932521733919837444657109121138264401398279810538326474939230019151898170977248566787726401) (661112877496232740869576915070370465181943734151891527517889521470360637710774133587780782765954627004506198703499664449) := rfl
  have hBridge2 : q11EdgeS000G011082F04LogP4 = N3.frac (148001998499918388123404545991005070515283069473713161319743727828835459250458874415832321) (718158811289866670796319180232567433721497684008891788072543720953465558228291416092413248298241) := rfl
  have hBridge3 : q11EdgeS000G011082F04LogY = N3.frac (-140050107809) (959461519967) := rfl
  have hInt4 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140050107809 : Int) * (-140050107809 : Int) * (920566408297385939681089 : Int) = (19614032697312522780481 : Int) * 959461519967 * 959461519967 := rfl
  have hBridge8 : (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) = N3.frac (19614032697312522780481) (920566408297385939681089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F04LogY ^ 2) = (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) := pow_two q11EdgeS000G011082F04LogY
  have hBridge10 : (q11EdgeS000G011082F04LogY ^ 2) = N3.frac (19614032697312522780481) (920566408297385939681089) := hBridge9.trans hBridge8
  have hInt11 : (718158811289866670796319180232567433721497684008891788072543720953465558228291416092413248298241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (661112877496232740869576915070370465181943734151891527517889521470360637710774133587780782765954627004506198703499664449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148001998499918388123404545991005070515283069473713161319743727828835459250458874415832321 : Int) * (19614032697312522780481 : Int) * (661112877496232740869576915070370465181943734151891527517889521470360637710774133587780782765954627004506198703499664449 : Int) = (2902916037844998212571932521733919837444657109121138264401398279810538326474939230019151898170977248566787726401 : Int) * 718158811289866670796319180232567433721497684008891788072543720953465558228291416092413248298241 * 920566408297385939681089 := rfl
  have hBridge15 : (q11EdgeS000G011082F04LogP4 * (q11EdgeS000G011082F04LogY ^ 2)) = N3.frac (2902916037844998212571932521733919837444657109121138264401398279810538326474939230019151898170977248566787726401) (661112877496232740869576915070370465181943734151891527517889521470360637710774133587780782765954627004506198703499664449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (661112877496232740869576915070370465181943734151891527517889521470360637710774133587780782765954627004506198703499664449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (661112877496232740869576915070370465181943734151891527517889521470360637710774133587780782765954627004506198703499664449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2902916037844998212571932521733919837444657109121138264401398279810538326474939230019151898170977248566787726401 : Int) * 661112877496232740869576915070370465181943734151891527517889521470360637710774133587780782765954627004506198703499664449 = (2902916037844998212571932521733919837444657109121138264401398279810538326474939230019151898170977248566787726401 : Int) * 661112877496232740869576915070370465181943734151891527517889521470360637710774133587780782765954627004506198703499664449 := rfl
  have hBridge19 : (q11EdgeS000G011082F04LogP4 * (q11EdgeS000G011082F04LogY ^ 2)) = q11EdgeS000G011082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F04LogY ^ 2) 4 q11EdgeS000G011082F04LogP4 q11EdgeS000G011082F04LogP5 q11EdgeS000G011082F04LogP4_exact hBridge19
theorem q11EdgeS000G011082F04LogP6_exact : (q11EdgeS000G011082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G011082F04LogP6 := by
  have hBridge1 : q11EdgeS000G011082F04LogP6 = N3.frac (56937890083844711750942647610458222267528224057104870629527038549365821232121798692359013810466252823929953641946587705982344811178881) (608598307115856682103787068413126475028875653180676402879008219007638333948352402259199340393990226552694530690626047215654181859118665570904961) := rfl
  have hBridge2 : q11EdgeS000G011082F04LogP5 = N3.frac (2902916037844998212571932521733919837444657109121138264401398279810538326474939230019151898170977248566787726401) (661112877496232740869576915070370465181943734151891527517889521470360637710774133587780782765954627004506198703499664449) := rfl
  have hBridge3 : q11EdgeS000G011082F04LogY = N3.frac (-140050107809) (959461519967) := rfl
  have hInt4 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140050107809 : Int) * (-140050107809 : Int) * (920566408297385939681089 : Int) = (19614032697312522780481 : Int) * 959461519967 * 959461519967 := rfl
  have hBridge8 : (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) = N3.frac (19614032697312522780481) (920566408297385939681089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F04LogY ^ 2) = (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) := pow_two q11EdgeS000G011082F04LogY
  have hBridge10 : (q11EdgeS000G011082F04LogY ^ 2) = N3.frac (19614032697312522780481) (920566408297385939681089) := hBridge9.trans hBridge8
  have hInt11 : (661112877496232740869576915070370465181943734151891527517889521470360637710774133587780782765954627004506198703499664449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (608598307115856682103787068413126475028875653180676402879008219007638333948352402259199340393990226552694530690626047215654181859118665570904961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2902916037844998212571932521733919837444657109121138264401398279810538326474939230019151898170977248566787726401 : Int) * (19614032697312522780481 : Int) * (608598307115856682103787068413126475028875653180676402879008219007638333948352402259199340393990226552694530690626047215654181859118665570904961 : Int) = (56937890083844711750942647610458222267528224057104870629527038549365821232121798692359013810466252823929953641946587705982344811178881 : Int) * 661112877496232740869576915070370465181943734151891527517889521470360637710774133587780782765954627004506198703499664449 * 920566408297385939681089 := rfl
  have hBridge15 : (q11EdgeS000G011082F04LogP5 * (q11EdgeS000G011082F04LogY ^ 2)) = N3.frac (56937890083844711750942647610458222267528224057104870629527038549365821232121798692359013810466252823929953641946587705982344811178881) (608598307115856682103787068413126475028875653180676402879008219007638333948352402259199340393990226552694530690626047215654181859118665570904961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (608598307115856682103787068413126475028875653180676402879008219007638333948352402259199340393990226552694530690626047215654181859118665570904961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (608598307115856682103787068413126475028875653180676402879008219007638333948352402259199340393990226552694530690626047215654181859118665570904961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56937890083844711750942647610458222267528224057104870629527038549365821232121798692359013810466252823929953641946587705982344811178881 : Int) * 608598307115856682103787068413126475028875653180676402879008219007638333948352402259199340393990226552694530690626047215654181859118665570904961 = (56937890083844711750942647610458222267528224057104870629527038549365821232121798692359013810466252823929953641946587705982344811178881 : Int) * 608598307115856682103787068413126475028875653180676402879008219007638333948352402259199340393990226552694530690626047215654181859118665570904961 := rfl
  have hBridge19 : (q11EdgeS000G011082F04LogP5 * (q11EdgeS000G011082F04LogY ^ 2)) = q11EdgeS000G011082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F04LogY ^ 2) 5 q11EdgeS000G011082F04LogP5 q11EdgeS000G011082F04LogP6 q11EdgeS000G011082F04LogP5_exact hBridge19
def q11EdgeS000G011082F04LogPositive : QI := ⟨((4249445304981 : Rat) / 1099511627776), ((4249445305045 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G011082F04LogPositive_exact : logPos q11EdgeS000G011082F04LogArgument q11EdgeS000G011082F04LogK = q11EdgeS000G011082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G011082F04LogArgument q11EdgeS000G011082F04LogK q11EdgeS000G011082F04LogDown q11EdgeS000G011082F04LogUp q11EdgeS000G011082F04LogY q11EdgeS000G011082F04LogH0 q11EdgeS000G011082F04LogP6 q11EdgeS000G011082F04LogPositive
    q11EdgeS000G011082F04LogDown_exact q11EdgeS000G011082F04LogUp_exact q11EdgeS000G011082F04LogY_exact q11EdgeS000G011082F04LogH0_exact q11EdgeS000G011082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F04LogDown = N3.frac (409705706079) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G011082F04LogUp = N3.frac (819411412159) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G011082F04LogY = N3.frac (-140050107809) (959461519967) := rfl
  have hBridge7 : q11EdgeS000G011082F04LogH0 = N3.frac (2307236643304063143587550869939764057249801008333494866687084794044453896451709371611492511345165706127635683598745875334252) (2290756120524446447113084010718833661855435038836304142849487191894799609667832372881660412284032782570613978507626337315785) := rfl
  have hBridge8 : q11EdgeS000G011082F04LogP6 = N3.frac (56937890083844711750942647610458222267528224057104870629527038549365821232121798692359013810466252823929953641946587705982344811178881) (608598307115856682103787068413126475028875653180676402879008219007638333948352402259199340393990226552694530690626047215654181859118665570904961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409705706079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409705706078 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G011082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (959461519967 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959461519966 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140050107809 : Int) * 1 < (0 : Int) * 959461519967 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140050107808 rfl
  have hBridge16 : q11EdgeS000G011082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G011082F04LogY) = N3.frac (140050107809) (959461519967) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140050107809) (959461519967))
  have hInt18 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2290756120524446447113084010718833661855435038836304142849487191894799609667832372881660412284032782570613978507626337315785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2197892349272093633328412464057256665477260211781910047799068075641883036254776756471206210988769971689657713327344235902284126961779095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140050107809 : Int) * (2307236643304063143587550869939764057249801008333494866687084794044453896451709371611492511345165706127635683598745875334252 : Int) * (2197892349272093633328412464057256665477260211781910047799068075641883036254776756471206210988769971689657713327344235902284126961779095 : Int) = (-323128740635609321227179946365335693553857879260902863505274308073850329336592020056525170277286612754144989402279772937756066510373868 : Int) * 959461519967 * 2290756120524446447113084010718833661855435038836304142849487191894799609667832372881660412284032782570613978507626337315785 := rfl
  have hBridge22 : (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogH0) = N3.frac (-323128740635609321227179946365335693553857879260902863505274308073850329336592020056525170277286612754144989402279772937756066510373868) (2197892349272093633328412464057256665477260211781910047799068075641883036254776756471206210988769971689657713327344235902284126961779095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2197892349272093633328412464057256665477260211781910047799068075641883036254776756471206210988769971689657713327344235902284126961779095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2197892349272093633328412464057256665477260211781910047799068075641883036254776756471206210988769971689657713327344235902284126961779095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-323128740635609321227179946365335693553857879260902863505274308073850329336592020056525170277286612754144989402279772937756066510373868 : Int) * (2197892349272093633328412464057256665477260211781910047799068075641883036254776756471206210988769971689657713327344235902284126961779095 : Int) = (-646257481271218642454359892730671387107715758521805727010548616147700658673184040113050340554573225508289978804559545875512133020747736 : Int) * 1 * 2197892349272093633328412464057256665477260211781910047799068075641883036254776756471206210988769971689657713327344235902284126961779095 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogH0)) = N3.frac (-646257481271218642454359892730671387107715758521805727010548616147700658673184040113050340554573225508289978804559545875512133020747736) (2197892349272093633328412464057256665477260211781910047799068075641883036254776756471206210988769971689657713327344235902284126961779095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (608598307115856682103787068413126475028875653180676402879008219007638333948352402259199340393990226552694530690626047215654181859118665570904961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (583926656794722924178633067906577342425813904415771719579463280606554296273101732346967203842861683400390977035875797500332669562789832727681225692760856287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140050107809 : Int) * (56937890083844711750942647610458222267528224057104870629527038549365821232121798692359013810466252823929953641946587705982344811178881 : Int) * (583926656794722924178633067906577342425813904415771719579463280606554296273101732346967203842861683400390977035875797500332669562789832727681225692760856287 : Int) = (7974157644659443929934046955220570264457812219147844504084259447519182232138479120683875108688718600547640702618991792842501385056214032433981729 : Int) * 959461519967 * 608598307115856682103787068413126475028875653180676402879008219007638333948352402259199340393990226552694530690626047215654181859118665570904961 := rfl
  have hBridge32 : ((-q11EdgeS000G011082F04LogY) * q11EdgeS000G011082F04LogP6) = N3.frac (7974157644659443929934046955220570264457812219147844504084259447519182232138479120683875108688718600547640702618991792842501385056214032433981729) (583926656794722924178633067906577342425813904415771719579463280606554296273101732346967203842861683400390977035875797500332669562789832727681225692760856287) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (959461519967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140050107809 : Int) * (-140050107809 : Int) * (920566408297385939681089 : Int) = (19614032697312522780481 : Int) * 959461519967 * 959461519967 := rfl
  have hBridge37 : (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) = N3.frac (19614032697312522780481) (920566408297385939681089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G011082F04LogY ^ 2) = (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogY) := pow_two q11EdgeS000G011082F04LogY
  have hBridge39 : (q11EdgeS000G011082F04LogY ^ 2) = N3.frac (19614032697312522780481) (920566408297385939681089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 920566408297385939681089 - (19614032697312522780481 : Int) * 1) * (920566408297385939681089 : Int) = (900952375600073416900608 : Int) * 1 * 920566408297385939681089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G011082F04LogY ^ 2)) = N3.frac (900952375600073416900608) (920566408297385939681089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (583926656794722924178633067906577342425813904415771719579463280606554296273101732346967203842861683400390977035875797500332669562789832727681225692760856287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (920566408297385939681089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (571485233301563940022228611078920966474680581693882094137931451583326602332221203908534079940404677080215843456147268210473474124422143071173855985233035264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (900952375600073416900608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7974157644659443929934046955220570264457812219147844504084259447519182232138479120683875108688718600547640702618991792842501385056214032433981729 : Int) * 920566408297385939681089 * (571485233301563940022228611078920966474680581693882094137931451583326602332221203908534079940404677080215843456147268210473474124422143071173855985233035264 : Int) = (7974157644659443929934046955220570264457812219147844504084259447519182232138479120683875108688718600547640702618991792842501385056214032433981729 : Int) * 583926656794722924178633067906577342425813904415771719579463280606554296273101732346967203842861683400390977035875797500332669562789832727681225692760856287 * (900952375600073416900608 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G011082F04LogY) * q11EdgeS000G011082F04LogP6) / ((1 : Rat) - (q11EdgeS000G011082F04LogY ^ 2))) = N3.frac (7974157644659443929934046955220570264457812219147844504084259447519182232138479120683875108688718600547640702618991792842501385056214032433981729) (571485233301563940022228611078920966474680581693882094137931451583326602332221203908534079940404677080215843456147268210473474124422143071173855985233035264) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (571485233301563940022228611078920966474680581693882094137931451583326602332221203908534079940404677080215843456147268210473474124422143071173855985233035264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (285742616650781970011114305539460483237340290846941047068965725791663301166110601954267039970202338540107921728073634105236737062211071535586927992616517632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7974157644659443929934046955220570264457812219147844504084259447519182232138479120683875108688718600547640702618991792842501385056214032433981729 : Int) * (285742616650781970011114305539460483237340290846941047068965725791663301166110601954267039970202338540107921728073634105236737062211071535586927992616517632 : Int) = (7974157644659443929934046955220570264457812219147844504084259447519182232138479120683875108688718600547640702618991792842501385056214032433981729 : Int) * 1 * 571485233301563940022228611078920966474680581693882094137931451583326602332221203908534079940404677080215843456147268210473474124422143071173855985233035264 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G011082F04LogY) * q11EdgeS000G011082F04LogP6) / ((1 : Rat) - (q11EdgeS000G011082F04LogY ^ 2)))) = N3.frac (7974157644659443929934046955220570264457812219147844504084259447519182232138479120683875108688718600547640702618991792842501385056214032433981729) (285742616650781970011114305539460483237340290846941047068965725791663301166110601954267039970202338540107921728073634105236737062211071535586927992616517632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G011082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G011082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G011082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G011082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819411412159 : Int) * 549755813888 - (409705706079 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G011082F04LogUp - q11EdgeS000G011082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819411412158 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409705706079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (819411412158 : Int) = (1 : Int) * 1099511627776 * (409705706079 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G011082F04LogUp - q11EdgeS000G011082F04LogDown) / q11EdgeS000G011082F04LogDown) = N3.frac (1) (819411412158) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2197892349272093633328412464057256665477260211781910047799068075641883036254776756471206210988769971689657713327344235902284126961779095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (285742616650781970011114305539460483237340290846941047068965725791663301166110601954267039970202338540107921728073634105236737062211071535586927992616517632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (36670302470183686151426335877564095348792003992024101040517268143263456982984193917464270129509300112647183288436116376838714589650420847066989092385786429440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-646257481271218642454359892730671387107715758521805727010548616147700658673184040113050340554573225508289978804559545875512133020747736 : Int) * 285742616650781970011114305539460483237340290846941047068965725791663301166110601954267039970202338540107921728073634105236737062211071535586927992616517632 - (7974157644659443929934046955220570264457812219147844504084259447519182232138479120683875108688718600547640702618991792842501385056214032433981729 : Int) * 2197892349272093633328412464057256665477260211781910047799068075641883036254776756471206210988769971689657713327344235902284126961779095) * (36670302470183686151426335877564095348792003992024101040517268143263456982984193917464270129509300112647183288436116376838714589650420847066989092385786429440 : Int) = (-10782355797331209306018929108297529833828576794544626842425309909831999361283650101994140786614794355018470175065439280240803481683355028269857169557467526027 : Int) * 2197892349272093633328412464057256665477260211781910047799068075641883036254776756471206210988769971689657713327344235902284126961779095 * 285742616650781970011114305539460483237340290846941047068965725791663301166110601954267039970202338540107921728073634105236737062211071535586927992616517632 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082F04LogY) * q11EdgeS000G011082F04LogP6) / ((1 : Rat) - (q11EdgeS000G011082F04LogY ^ 2))))) = N3.frac (-10782355797331209306018929108297529833828576794544626842425309909831999361283650101994140786614794355018470175065439280240803481683355028269857169557467526027) (36670302470183686151426335877564095348792003992024101040517268143263456982984193917464270129509300112647183288436116376838714589650420847066989092385786429440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G011082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (36670302470183686151426335877564095348792003992024101040517268143263456982984193917464270129509300112647183288436116376838714589650420847066989092385786429440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3497152564066284766333230579143914732817840956880960563708998503042550752924365417238642704916887294068067864268886220630523165669481358248423489798144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10782355797331209306018929108297529833828576794544626842425309909831999361283650101994140786614794355018470175065439280240803481683355028269857169557467526027 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 36670302470183686151426335877564095348792003992024101040517268143263456982984193917464270129509300112647183288436116376838714589650420847066989092385786429440) * (3497152564066284766333230579143914732817840956880960563708998503042550752924365417238642704916887294068067864268886220630523165669481358248423489798144000000000000000000000 : Int) = (13515963059196291990248706664334961250385318816866973610127349640134018712313122073717484604106903378712933416042549589985453316704137175246663467003010859817482849215885413 : Int) * 36670302470183686151426335877564095348792003992024101040517268143263456982984193917464270129509300112647183288436116376838714589650420847066989092385786429440 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082F04LogY) * q11EdgeS000G011082F04LogP6) / ((1 : Rat) - (q11EdgeS000G011082F04LogY ^ 2))))) + ((q11EdgeS000G011082F04LogK : Rat) * L2.lo)) = N3.frac (13515963059196291990248706664334961250385318816866973610127349640134018712313122073717484604106903378712933416042549589985453316704137175246663467003010859817482849215885413) (3497152564066284766333230579143914732817840956880960563708998503042550752924365417238642704916887294068067864268886220630523165669481358248423489798144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2197892349272093633328412464057256665477260211781910047799068075641883036254776756471206210988769971689657713327344235902284126961779095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (285742616650781970011114305539460483237340290846941047068965725791663301166110601954267039970202338540107921728073634105236737062211071535586927992616517632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (110010907410551058454279007632692286046376011976072303121551804429790370948952581752392810388527900337941549865308349130516143768951262541200967277157359288320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-646257481271218642454359892730671387107715758521805727010548616147700658673184040113050340554573225508289978804559545875512133020747736 : Int) * 285742616650781970011114305539460483237340290846941047068965725791663301166110601954267039970202338540107921728073634105236737062211071535586927992616517632 + (7974157644659443929934046955220570264457812219147844504084259447519182232138479120683875108688718600547640702618991792842501385056214032433981729 : Int) * 2197892349272093633328412464057256665477260211781910047799068075641883036254776756471206210988769971689657713327344235902284126961779095) * (110010907410551058454279007632692286046376011976072303121551804429790370948952581752392810388527900337941549865308349130516143768951262541200967277157359288320 : Int) = (-32347067385853526531669015498843373345965891280001365118532089461351118309261179987235793436917799231365097202774634499705786764561339018316286703698236646751 : Int) * 2197892349272093633328412464057256665477260211781910047799068075641883036254776756471206210988769971689657713327344235902284126961779095 * 285742616650781970011114305539460483237340290846941047068965725791663301166110601954267039970202338540107921728073634105236737062211071535586927992616517632 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082F04LogY) * q11EdgeS000G011082F04LogP6) / ((1 : Rat) - (q11EdgeS000G011082F04LogY ^ 2))))) = N3.frac (-32347067385853526531669015498843373345965891280001365118532089461351118309261179987235793436917799231365097202774634499705786764561339018316286703698236646751) (110010907410551058454279007632692286046376011976072303121551804429790370948952581752392810388527900337941549865308349130516143768951262541200967277157359288320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (110010907410551058454279007632692286046376011976072303121551804429790370948952581752392810388527900337941549865308349130516143768951262541200967277157359288320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819411412158 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (110010907410551058454279007632692286046376011976072303121551804429790370948952581752392810388527900337941549865308349130516143768951262541200967277157359288320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-32347067385853526531669015498843373345965891280001365118532089461351118309261179987235793436917799231365097202774634499705786764561339018316286703698236646751 : Int) * 819411412158 + (1 : Int) * 110010907410551058454279007632692286046376011976072303121551804429790370948952581752392810388527900337941549865308349130516143768951262541200967277157359288320) * (110010907410551058454279007632692286046376011976072303121551804429790370948952581752392810388527900337941549865308349130516143768951262541200967277157359288320 : Int) = (-32347067385719270520856539032203795075235584537250035769678253549675231458926466503167221725019846704547406993328605333623296640675338387176720438027104527711 : Int) * 110010907410551058454279007632692286046376011976072303121551804429790370948952581752392810388527900337941549865308349130516143768951262541200967277157359288320 * 819411412158 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082F04LogY) * q11EdgeS000G011082F04LogP6) / ((1 : Rat) - (q11EdgeS000G011082F04LogY ^ 2))))) + ((q11EdgeS000G011082F04LogUp - q11EdgeS000G011082F04LogDown) / q11EdgeS000G011082F04LogDown)) = N3.frac (-32347067385719270520856539032203795075235584537250035769678253549675231458926466503167221725019846704547406993328605333623296640675338387176720438027104527711) (110010907410551058454279007632692286046376011976072303121551804429790370948952581752392810388527900337941549865308349130516143768951262541200967277157359288320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G011082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (110010907410551058454279007632692286046376011976072303121551804429790370948952581752392810388527900337941549865308349130516143768951262541200967277157359288320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10491457692198854298999691737431744198453522870642881691126995509127652258773096251715928114750661882204203592806658661891569497008444074745270469394432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-32347067385719270520856539032203795075235584537250035769678253549675231458926466503167221725019846704547406993328605333623296640675338387176720438027104527711 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 110010907410551058454279007632692286046376011976072303121551804429790370948952581752392810388527900337941549865308349130516143768951262541200967277157359288320) * (10491457692198854298999691737431744198453522870642881691126995509127652258773096251715928114750661882204203592806658661891569497008444074745270469394432000000000000000000000 : Int) = (40547889178187245320975413218975352346372308903086958892847328714301325283253395402575063414344621788801302574539742877500950242429475505119257896475170048326159733452304081 : Int) * 110010907410551058454279007632692286046376011976072303121551804429790370948952581752392810388527900337941549865308349130516143768951262541200967277157359288320 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082F04LogY) * q11EdgeS000G011082F04LogP6) / ((1 : Rat) - (q11EdgeS000G011082F04LogY ^ 2))))) + ((q11EdgeS000G011082F04LogUp - q11EdgeS000G011082F04LogDown) / q11EdgeS000G011082F04LogDown)) + ((q11EdgeS000G011082F04LogK : Rat) * L2.hi)) = N3.frac (40547889178187245320975413218975352346372308903086958892847328714301325283253395402575063414344621788801302574539742877500950242429475505119257896475170048326159733452304081) (10491457692198854298999691737431744198453522870642881691126995509127652258773096251715928114750661882204203592806658661891569497008444074745270469394432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3497152564066284766333230579143914732817840956880960563708998503042550752924365417238642704916887294068067864268886220630523165669481358248423489798144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249445304981 : Int) * 3497152564066284766333230579143914732817840956880960563708998503042550752924365417238642704916887294068067864268886220630523165669481358248423489798144000000000000000000000 ≤ (13515963059196291990248706664334961250385318816866973610127349640134018712313122073717484604106903378712933416042549589985453316704137175246663467003010859817482849215885413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3460042131236844116464489227676905015162265363338577184718192486993127394154800559767353049127130445345413345645196554689117502987446349633762563170653804320535684724031488 rfl
  have hInt115 : (13515963059196291990248706664334961250385318816866973610127349640134018712313122073717484604106903378712933416042549589985453316704137175246663467003010859817482849215885413 : Int) * 1099511627776 < ((4249445304981 : Int)+1) * 3497152564066284766333230579143914732817840956880960563708998503042550752924365417238642704916887294068067864268886220630523165669481358248423489798144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37110432829440649868741351467009717655575593542383378990806016049423358769564857471289655789756848722654518623689665941405662682035008614660926627490195679464315275968511 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082F04LogY) * q11EdgeS000G011082F04LogP6) / ((1 : Rat) - (q11EdgeS000G011082F04LogY ^ 2))))) + ((q11EdgeS000G011082F04LogK : Rat) * L2.lo))) = N3.frac (4249445304981) 1099511627776 := root129_rdn_cert (4249445304981 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10491457692198854298999691737431744198453522870642881691126995509127652258773096251715928114750661882204203592806658661891569497008444074745270469394432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249445305045 : Int)-1) * 10491457692198854298999691737431744198453522870642881691126995509127652258773096251715928114750661882204203592806658661891569497008444074745270469394432000000000000000000000 < (40547889178187245320975413218975352346372308903086958892847328714301325283253395402575063414344621788801302574539742877500950242429475505119257896475170048326159733452304081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7332350067060345237213010656650562469168263213807138686621073626409425610897640712277233211851950027919883649366568773441156865864864346448756406381464691129140158037753855 rfl
  have hInt119 : (40547889178187245320975413218975352346372308903086958892847328714301325283253395402575063414344621788801302574539742877500950242429475505119257896475170048326159733452304081 : Int) * 1099511627776 ≤ (4249445305045 : Int) * 10491457692198854298999691737431744198453522870642881691126995509127652258773096251715928114750661882204203592806658661891569497008444074745270469394432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3159107625138509061786681080781181729285259656835743004505921882718226647875455539438694902898711854284319943440089888450412631143579728296514063012967308870859841962246144 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082F04LogY) * q11EdgeS000G011082F04LogP6) / ((1 : Rat) - (q11EdgeS000G011082F04LogY ^ 2))))) + ((q11EdgeS000G011082F04LogUp - q11EdgeS000G011082F04LogDown) / q11EdgeS000G011082F04LogDown)) + ((q11EdgeS000G011082F04LogK : Rat) * L2.hi))) = N3.frac (4249445305045) 1099511627776 := root129_rup_cert (4249445305045 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G011082F04LogPositive.lo = N3.frac (4249445304981) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G011082F04LogPositive.hi = N3.frac (4249445305045) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249445304981 : Int) * 1099511627776 = (4249445304981 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082F04LogY) * q11EdgeS000G011082F04LogP6) / ((1 : Rat) - (q11EdgeS000G011082F04LogY ^ 2))))) + ((q11EdgeS000G011082F04LogK : Rat) * L2.lo))) = q11EdgeS000G011082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249445305045 : Int) * 1099511627776 = (4249445305045 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G011082F04LogY * q11EdgeS000G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082F04LogY) * q11EdgeS000G011082F04LogP6) / ((1 : Rat) - (q11EdgeS000G011082F04LogY ^ 2))))) + ((q11EdgeS000G011082F04LogUp - q11EdgeS000G011082F04LogDown) / q11EdgeS000G011082F04LogDown)) + ((q11EdgeS000G011082F04LogK : Rat) * L2.hi))) = q11EdgeS000G011082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G011082F04LogValue : QI := ⟨((4249445304981 : Rat) / 1099511627776), ((4249445305045 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G011082F04LogValue_exact : logI q11EdgeS000G011082F04LogArgument = q11EdgeS000G011082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G011082F04LogArgument q11EdgeS000G011082F04LogK q11EdgeS000G011082F04LogPositive q11EdgeS000G011082F04LogValue q11EdgeS000G011082F04LogK_exact q11EdgeS000G011082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F04LogArgument = N3.frac (74536630831553579706842242253667364931040361) (1562743144776808804440516743304534025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562743144776808804440516743304534025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562743144776808804440516743304534024999999 rfl
  have hInt7 : (0 : Int) * 1562743144776808804440516743304534025000000 < (74536630831553579706842242253667364931040361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74536630831553579706842242253667364931040360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G011082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082F04LogPositive.lo = N3.frac (4249445304981) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G011082F04LogPositive.hi = N3.frac (4249445305045) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G011082F04LogValue.lo = N3.frac (4249445304981) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G011082F04LogValue.hi = N3.frac (4249445305045) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4249445304981 : Int) * 1099511627776 = (4249445304981 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G011082F04LogPositive.lo = q11EdgeS000G011082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4249445305045 : Int) * 1099511627776 = (4249445305045 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G011082F04LogPositive.hi = q11EdgeS000G011082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G011082F04AtanMagnitude : Rat := ((8633423036003266236269 : Rat) / 25249019025000000000)
def q11EdgeS000G011082F04AtanReduced : Rat := ((25249019025000000000 : Rat) / 8633423036003266236269)
def q11EdgeS000G011082F04AtanRatio : Rat := ((25249019025000000000 : Rat) / 8633423036003266236269)
def q11EdgeS000G011082F04AtanDown : Rat := ((3215594775 : Rat) / 1099511627776)
def q11EdgeS000G011082F04AtanUp : Rat := ((401949347 : Rat) / 137438953472)
def q11EdgeS000G011082F04AtanIndex : Nat := 0
theorem q11EdgeS000G011082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G011082F04AtanArgument = q11EdgeS000G011082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G011082F04AtanArgument = N3.frac (8633423036003266236269) (25249019025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt5 : (0 : Int) * 25249019025000000000 ≤ (8633423036003266236269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8633423036003266236269 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G011082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G011082F04AtanMagnitude = N3.frac (8633423036003266236269) (25249019025000000000) := rfl
  have hInt8 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8633423036003266236269 : Int) * 25249019025000000000 = (8633423036003266236269 : Int) * 25249019025000000000 := rfl
  have hBridge11 : q11EdgeS000G011082F04AtanArgument = q11EdgeS000G011082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G011082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G011082F04AtanMagnitude = q11EdgeS000G011082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G011082F04AtanMagnitude = N3.frac (8633423036003266236269) (25249019025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt5 : (1 : Int) * 25249019025000000000 < (8633423036003266236269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8608174016978266236268 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G011082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8633423036003266236269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8633423036003266236269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 25249019025000000000 * (8633423036003266236269 : Int) = (25249019025000000000 : Int) * 1 * (8633423036003266236269 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G011082F04AtanMagnitude) = N3.frac (25249019025000000000) (8633423036003266236269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G011082F04AtanReduced = N3.frac (25249019025000000000) (8633423036003266236269) := rfl
  have hInt14 : (8633423036003266236269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8633423036003266236269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (25249019025000000000 : Int) * 8633423036003266236269 = (25249019025000000000 : Int) * 8633423036003266236269 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G011082F04AtanMagnitude) = q11EdgeS000G011082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G011082F04AtanIndex_exact : atIdx q11EdgeS000G011082F04AtanReduced = q11EdgeS000G011082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G011082F04AtanReduced = N3.frac (25249019025000000000) (8633423036003266236269) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8633423036003266236269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8633423036003266236268 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (25249019025000000000 : Int) * 8 < (1 : Int) * 8633423036003266236269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8431430883803266236268 rfl
  have hBridge13 : q11EdgeS000G011082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G011082F04AtanIndex]
theorem q11EdgeS000G011082F04AtanRatio_exact : (q11EdgeS000G011082F04AtanReduced - (q11EdgeS000G011082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G011082F04AtanReduced * ((q11EdgeS000G011082F04AtanIndex : Rat) / 4)) = q11EdgeS000G011082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G011082F04AtanReduced = N3.frac (25249019025000000000) (8633423036003266236269) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G011082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G011082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G011082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G011082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8633423036003266236269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8633423036003266236269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((25249019025000000000 : Int) * 1 - (0 : Int) * 8633423036003266236269) * (8633423036003266236269 : Int) = (25249019025000000000 : Int) * 8633423036003266236269 * 1 := rfl
  have hBridge16 : (q11EdgeS000G011082F04AtanReduced - ((q11EdgeS000G011082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (25249019025000000000) (8633423036003266236269) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8633423036003266236269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25249019025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8633423036003266236269 * 1 := rfl
  have hBridge22 : (q11EdgeS000G011082F04AtanReduced * ((q11EdgeS000G011082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G011082F04AtanReduced * ((q11EdgeS000G011082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8633423036003266236269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8633423036003266236269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (25249019025000000000 : Int) * 1 * (8633423036003266236269 : Int) = (25249019025000000000 : Int) * 8633423036003266236269 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082F04AtanReduced - ((q11EdgeS000G011082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082F04AtanReduced * ((q11EdgeS000G011082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (25249019025000000000) (8633423036003266236269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G011082F04AtanRatio = N3.frac (25249019025000000000) (8633423036003266236269) := rfl
  have hInt35 : (8633423036003266236269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8633423036003266236269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (25249019025000000000 : Int) * 8633423036003266236269 = (25249019025000000000 : Int) * 8633423036003266236269 := rfl
  have hBridge38 : ((q11EdgeS000G011082F04AtanReduced - ((q11EdgeS000G011082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082F04AtanReduced * ((q11EdgeS000G011082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G011082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G011082F04AtanDown_exact : rdn q11EdgeS000G011082F04AtanRatio = q11EdgeS000G011082F04AtanDown := by
  have hBridge1 : q11EdgeS000G011082F04AtanRatio = N3.frac (25249019025000000000) (8633423036003266236269) := rfl
  have hInt2 : 0 < (8633423036003266236269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (3215594775 : Int) * 8633423036003266236269 ≤ (25249019025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2988202646119488105525 rfl
  have hInt4 : (25249019025000000000 : Int) * 1099511627776 < ((3215594775 : Int)+1) * 8633423036003266236269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5645220389883778130743 rfl
  have hBridge5 : (rdn q11EdgeS000G011082F04AtanRatio) = N3.frac (3215594775) 1099511627776 := root129_rdn_cert (3215594775 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082F04AtanDown = N3.frac (3215594775) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3215594775 : Int) * 1099511627776 = (3215594775 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G011082F04AtanRatio) = q11EdgeS000G011082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G011082F04AtanUp_exact : rup q11EdgeS000G011082F04AtanRatio = q11EdgeS000G011082F04AtanUp := by
  have hBridge1 : q11EdgeS000G011082F04AtanRatio = N3.frac (25249019025000000000) (8633423036003266236269) := rfl
  have hInt2 : 0 < (8633423036003266236269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((3215594776 : Int)-1) * 8633423036003266236269 < (25249019025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2988202646119488105524 rfl
  have hInt4 : (25249019025000000000 : Int) * 1099511627776 ≤ (3215594776 : Int) * 8633423036003266236269 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5645220389883778130744 rfl
  have hBridge5 : (rup q11EdgeS000G011082F04AtanRatio) = N3.frac (3215594776) 1099511627776 := root129_rup_cert (3215594776 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082F04AtanUp = N3.frac (401949347) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3215594776 : Int) * 137438953472 = (401949347 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G011082F04AtanRatio) = q11EdgeS000G011082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G011082F04AtanH0 : Rat := ((198832673736153804296164694169667861177412419367702481383190038263145921539514576043611313218664721240284038574171690565577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS000G011082F04AtanH1 : Rat := ((164470157730027380592705005782497639077579498378909353866392514182027887773439700556053692640027477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS000G011082F04AtanH2 : Rat := ((136046392833484018060769277159893568606193971805732284022826897839895500877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G011082F04AtanH3 : Rat := ((16076411063922703430909216614583765088365995227111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G011082F04AtanH4 : Rat := ((13298090955313107856062311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G011082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082F04AtanP1 : Rat := ((10340049757007300625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G011082F04AtanP2 : Rat := ((106916628977386736700514449549125390625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G011082F04AtanP3 : Rat := ((1105523263477667443529605449880046948197800911679931640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G011082F04AtanP4 : Rat := ((11431165551888173235170534700217973451648793422501642192701975879058837890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G011082F04AtanP5 : Rat := ((118198820587111531204506244775273941120649336520111747159229163913215292982311477756500244140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G011082F04AtanP6 : Rat := ((1222181686090312110827601494716053732896264964083386637389065097452259306705227518272740242329006254673004150390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G011082F04AtanH6_exact : hsum (-q11EdgeS000G011082F04AtanDown ^ 2) 6 0 = q11EdgeS000G011082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G011082F04AtanDown = N3.frac (3215594775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3215594775 : Int) * (3215594775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10340049757007300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F04AtanDown ^ 2) = (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) := pow_two q11EdgeS000G011082F04AtanDown
  have hBridge8 : (q11EdgeS000G011082F04AtanDown ^ 2) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F04AtanDown ^ 2)) = N3.frac (-10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G011082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G011082F04AtanH5_exact : hsum (-q11EdgeS000G011082F04AtanDown ^ 2) 5 1 = q11EdgeS000G011082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G011082F04AtanDown = N3.frac (3215594775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3215594775 : Int) * (3215594775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10340049757007300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F04AtanDown ^ 2) = (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) := pow_two q11EdgeS000G011082F04AtanDown
  have hBridge8 : (q11EdgeS000G011082F04AtanDown ^ 2) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F04AtanDown ^ 2)) = N3.frac (-10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10340049757007300625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F04AtanDown ^ 2)) * q11EdgeS000G011082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082F04AtanDown ^ 2)) * q11EdgeS000G011082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082F04AtanDown ^ 2)) * q11EdgeS000G011082F04AtanH6)) = q11EdgeS000G011082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F04AtanDown ^ 2) 5 0 q11EdgeS000G011082F04AtanH6 q11EdgeS000G011082F04AtanH5 q11EdgeS000G011082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_93c737ac5faa471e : q11EdgeS000G011082F04AtanH4 = N3.frac (13298090955313107856062311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G011082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F04AtanH4_exact : hsum (-q11EdgeS000G011082F04AtanDown ^ 2) 4 2 = q11EdgeS000G011082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G011082F04AtanDown = N3.frac (3215594775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3215594775 : Int) * (3215594775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10340049757007300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F04AtanDown ^ 2) = (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) := pow_two q11EdgeS000G011082F04AtanDown
  have hBridge8 : (q11EdgeS000G011082F04AtanDown ^ 2) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F04AtanDown ^ 2)) = N3.frac (-10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F04AtanH4 = N3.frac (13298090955313107856062311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_93c737ac5faa471e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10340049757007300625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10340049757007300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F04AtanDown ^ 2)) * q11EdgeS000G011082F04AtanH5) = N3.frac (-10340049757007300625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10340049757007300625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298090955313107856062311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082F04AtanDown ^ 2)) * q11EdgeS000G011082F04AtanH5)) = N3.frac (13298090955313107856062311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298090955313107856062311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298090955313107856062311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082F04AtanDown ^ 2)) * q11EdgeS000G011082F04AtanH5)) = q11EdgeS000G011082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F04AtanDown ^ 2) 4 1 q11EdgeS000G011082F04AtanH5 q11EdgeS000G011082F04AtanH4 q11EdgeS000G011082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5f770db2abae5d6d : q11EdgeS000G011082F04AtanH3 = N3.frac (16076411063922703430909216614583765088365995227111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G011082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F04AtanH3_exact : hsum (-q11EdgeS000G011082F04AtanDown ^ 2) 3 3 = q11EdgeS000G011082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G011082F04AtanDown = N3.frac (3215594775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3215594775 : Int) * (3215594775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10340049757007300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F04AtanDown ^ 2) = (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) := pow_two q11EdgeS000G011082F04AtanDown
  have hBridge8 : (q11EdgeS000G011082F04AtanDown ^ 2) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F04AtanDown ^ 2)) = N3.frac (-10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F04AtanH3 = N3.frac (16076411063922703430909216614583765088365995227111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5f770db2abae5d6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F04AtanH4 = N3.frac (13298090955313107856062311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_93c737ac5faa471e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10340049757007300625 : Int) * (13298090955313107856062311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-15278102461238475902363613621161121323249375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F04AtanDown ^ 2)) * q11EdgeS000G011082F04AtanH4) = N3.frac (-15278102461238475902363613621161121323249375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-15278102461238475902363613621161121323249375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076411063922703430909216614583765088365995227111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082F04AtanDown ^ 2)) * q11EdgeS000G011082F04AtanH4)) = N3.frac (16076411063922703430909216614583765088365995227111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076411063922703430909216614583765088365995227111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076411063922703430909216614583765088365995227111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082F04AtanDown ^ 2)) * q11EdgeS000G011082F04AtanH4)) = q11EdgeS000G011082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F04AtanDown ^ 2) 3 2 q11EdgeS000G011082F04AtanH4 q11EdgeS000G011082F04AtanH3 q11EdgeS000G011082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f1ab0457de09115e : q11EdgeS000G011082F04AtanH2 = N3.frac (136046392833484018060769277159893568606193971805732284022826897839895500877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G011082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F04AtanH2_exact : hsum (-q11EdgeS000G011082F04AtanDown ^ 2) 2 4 = q11EdgeS000G011082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G011082F04AtanDown = N3.frac (3215594775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3215594775 : Int) * (3215594775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10340049757007300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F04AtanDown ^ 2) = (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) := pow_two q11EdgeS000G011082F04AtanDown
  have hBridge8 : (q11EdgeS000G011082F04AtanDown ^ 2) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F04AtanDown ^ 2)) = N3.frac (-10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F04AtanH2 = N3.frac (136046392833484018060769277159893568606193971805732284022826897839895500877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f1ab0457de09115e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F04AtanH3 = N3.frac (16076411063922703430909216614583765088365995227111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5f770db2abae5d6d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10340049757007300625 : Int) * (16076411063922703430909216614583765088365995227111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-166230890315063428926079462231422504457650738075150507355931927244375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F04AtanDown ^ 2)) * q11EdgeS000G011082F04AtanH3) = N3.frac (-166230890315063428926079462231422504457650738075150507355931927244375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-166230890315063428926079462231422504457650738075150507355931927244375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136046392833484018060769277159893568606193971805732284022826897839895500877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082F04AtanDown ^ 2)) * q11EdgeS000G011082F04AtanH3)) = N3.frac (136046392833484018060769277159893568606193971805732284022826897839895500877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136046392833484018060769277159893568606193971805732284022826897839895500877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136046392833484018060769277159893568606193971805732284022826897839895500877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082F04AtanDown ^ 2)) * q11EdgeS000G011082F04AtanH3)) = q11EdgeS000G011082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F04AtanDown ^ 2) 2 3 q11EdgeS000G011082F04AtanH3 q11EdgeS000G011082F04AtanH2 q11EdgeS000G011082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_38614720b57409f8 : q11EdgeS000G011082F04AtanH1 = N3.frac (164470157730027380592705005782497639077579498378909353866392514182027887773439700556053692640027477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G011082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F04AtanH1_exact : hsum (-q11EdgeS000G011082F04AtanDown ^ 2) 1 5 = q11EdgeS000G011082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G011082F04AtanDown = N3.frac (3215594775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3215594775 : Int) * (3215594775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10340049757007300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F04AtanDown ^ 2) = (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) := pow_two q11EdgeS000G011082F04AtanDown
  have hBridge8 : (q11EdgeS000G011082F04AtanDown ^ 2) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F04AtanDown ^ 2)) = N3.frac (-10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F04AtanH1 = N3.frac (164470157730027380592705005782497639077579498378909353866392514182027887773439700556053692640027477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_38614720b57409f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F04AtanH2 = N3.frac (136046392833484018060769277159893568606193971805732284022826897839895500877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f1ab0457de09115e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10340049757007300625 : Int) * (136046392833484018060769277159893568606193971805732284022826897839895500877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-281345294231917237221864185957915609583280850969806509896540094343703889873931904796018029625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F04AtanDown ^ 2)) * q11EdgeS000G011082F04AtanH2) = N3.frac (-281345294231917237221864185957915609583280850969806509896540094343703889873931904796018029625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-281345294231917237221864185957915609583280850969806509896540094343703889873931904796018029625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164470157730027380592705005782497639077579498378909353866392514182027887773439700556053692640027477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082F04AtanDown ^ 2)) * q11EdgeS000G011082F04AtanH2)) = N3.frac (164470157730027380592705005782497639077579498378909353866392514182027887773439700556053692640027477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164470157730027380592705005782497639077579498378909353866392514182027887773439700556053692640027477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164470157730027380592705005782497639077579498378909353866392514182027887773439700556053692640027477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082F04AtanDown ^ 2)) * q11EdgeS000G011082F04AtanH2)) = q11EdgeS000G011082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F04AtanDown ^ 2) 1 4 q11EdgeS000G011082F04AtanH2 q11EdgeS000G011082F04AtanH1 q11EdgeS000G011082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0bf7b93b7cf24d4f : q11EdgeS000G011082F04AtanH0 = N3.frac (198832673736153804296164694169667861177412419367702481383190038263145921539514576043611313218664721240284038574171690565577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G011082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F04AtanH0_exact : hsum (-q11EdgeS000G011082F04AtanDown ^ 2) 0 6 = q11EdgeS000G011082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G011082F04AtanDown = N3.frac (3215594775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3215594775 : Int) * (3215594775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10340049757007300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F04AtanDown ^ 2) = (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) := pow_two q11EdgeS000G011082F04AtanDown
  have hBridge8 : (q11EdgeS000G011082F04AtanDown ^ 2) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F04AtanDown ^ 2)) = N3.frac (-10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F04AtanH0 = N3.frac (198832673736153804296164694169667861177412419367702481383190038263145921539514576043611313218664721240284038574171690565577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0bf7b93b7cf24d4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F04AtanH1 = N3.frac (164470157730027380592705005782497639077579498378909353866392514182027887773439700556053692640027477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_38614720b57409f8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10340049757007300625 : Int) * (164470157730027380592705005782497639077579498378909353866392514182027887773439700556053692640027477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-566876538157107341082074564053145974926680147729104770732190483945355782195942871378983905891780280505667729866424375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F04AtanDown ^ 2)) * q11EdgeS000G011082F04AtanH1) = N3.frac (-566876538157107341082074564053145974926680147729104770732190483945355782195942871378983905891780280505667729866424375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-566876538157107341082074564053145974926680147729104770732190483945355782195942871378983905891780280505667729866424375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198832673736153804296164694169667861177412419367702481383190038263145921539514576043611313218664721240284038574171690565577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082F04AtanDown ^ 2)) * q11EdgeS000G011082F04AtanH1)) = N3.frac (198832673736153804296164694169667861177412419367702481383190038263145921539514576043611313218664721240284038574171690565577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198832673736153804296164694169667861177412419367702481383190038263145921539514576043611313218664721240284038574171690565577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198832673736153804296164694169667861177412419367702481383190038263145921539514576043611313218664721240284038574171690565577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082F04AtanDown ^ 2)) * q11EdgeS000G011082F04AtanH1)) = q11EdgeS000G011082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F04AtanDown ^ 2) 0 5 q11EdgeS000G011082F04AtanH1 q11EdgeS000G011082F04AtanH0 q11EdgeS000G011082F04AtanH1_exact hBridge33
theorem q11EdgeS000G011082F04AtanP0_exact : (q11EdgeS000G011082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G011082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G011082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9031e57d91bf6515 : q11EdgeS000G011082F04AtanP1 = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G011082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F04AtanP1_exact : (q11EdgeS000G011082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G011082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G011082F04AtanP1 = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9031e57d91bf6515
  have hBridge2 : q11EdgeS000G011082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082F04AtanDown = N3.frac (3215594775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3215594775 : Int) * (3215594775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10340049757007300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F04AtanDown ^ 2) = (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) := pow_two q11EdgeS000G011082F04AtanDown
  have hBridge10 : (q11EdgeS000G011082F04AtanDown ^ 2) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10340049757007300625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10340049757007300625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F04AtanP0 * (q11EdgeS000G011082F04AtanDown ^ 2)) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10340049757007300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10340049757007300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F04AtanP0 * (q11EdgeS000G011082F04AtanDown ^ 2)) = q11EdgeS000G011082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F04AtanDown ^ 2) 0 q11EdgeS000G011082F04AtanP0 q11EdgeS000G011082F04AtanP1 q11EdgeS000G011082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ba8d0ca26ae9699b : q11EdgeS000G011082F04AtanP2 = N3.frac (106916628977386736700514449549125390625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G011082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F04AtanP2_exact : (q11EdgeS000G011082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G011082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G011082F04AtanP2 = N3.frac (106916628977386736700514449549125390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ba8d0ca26ae9699b
  have hBridge2 : q11EdgeS000G011082F04AtanP1 = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9031e57d91bf6515
  have hBridge3 : q11EdgeS000G011082F04AtanDown = N3.frac (3215594775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3215594775 : Int) * (3215594775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10340049757007300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F04AtanDown ^ 2) = (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) := pow_two q11EdgeS000G011082F04AtanDown
  have hBridge10 : (q11EdgeS000G011082F04AtanDown ^ 2) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10340049757007300625 : Int) * (10340049757007300625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (106916628977386736700514449549125390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F04AtanP1 * (q11EdgeS000G011082F04AtanDown ^ 2)) = N3.frac (106916628977386736700514449549125390625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106916628977386736700514449549125390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (106916628977386736700514449549125390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F04AtanP1 * (q11EdgeS000G011082F04AtanDown ^ 2)) = q11EdgeS000G011082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F04AtanDown ^ 2) 1 q11EdgeS000G011082F04AtanP1 q11EdgeS000G011082F04AtanP2 q11EdgeS000G011082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c05acacd644e9a16 : q11EdgeS000G011082F04AtanP3 = N3.frac (1105523263477667443529605449880046948197800911679931640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G011082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F04AtanP3_exact : (q11EdgeS000G011082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G011082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G011082F04AtanP3 = N3.frac (1105523263477667443529605449880046948197800911679931640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c05acacd644e9a16
  have hBridge2 : q11EdgeS000G011082F04AtanP2 = N3.frac (106916628977386736700514449549125390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ba8d0ca26ae9699b
  have hBridge3 : q11EdgeS000G011082F04AtanDown = N3.frac (3215594775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3215594775 : Int) * (3215594775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10340049757007300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F04AtanDown ^ 2) = (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) := pow_two q11EdgeS000G011082F04AtanDown
  have hBridge10 : (q11EdgeS000G011082F04AtanDown ^ 2) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106916628977386736700514449549125390625 : Int) * (10340049757007300625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1105523263477667443529605449880046948197800911679931640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F04AtanP2 * (q11EdgeS000G011082F04AtanDown ^ 2)) = N3.frac (1105523263477667443529605449880046948197800911679931640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1105523263477667443529605449880046948197800911679931640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1105523263477667443529605449880046948197800911679931640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F04AtanP2 * (q11EdgeS000G011082F04AtanDown ^ 2)) = q11EdgeS000G011082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F04AtanDown ^ 2) 2 q11EdgeS000G011082F04AtanP2 q11EdgeS000G011082F04AtanP3 q11EdgeS000G011082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a4ac88b961de698b : q11EdgeS000G011082F04AtanP4 = N3.frac (11431165551888173235170534700217973451648793422501642192701975879058837890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G011082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F04AtanP4_exact : (q11EdgeS000G011082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G011082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G011082F04AtanP4 = N3.frac (11431165551888173235170534700217973451648793422501642192701975879058837890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a4ac88b961de698b
  have hBridge2 : q11EdgeS000G011082F04AtanP3 = N3.frac (1105523263477667443529605449880046948197800911679931640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c05acacd644e9a16
  have hBridge3 : q11EdgeS000G011082F04AtanDown = N3.frac (3215594775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3215594775 : Int) * (3215594775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10340049757007300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F04AtanDown ^ 2) = (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) := pow_two q11EdgeS000G011082F04AtanDown
  have hBridge10 : (q11EdgeS000G011082F04AtanDown ^ 2) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1105523263477667443529605449880046948197800911679931640625 : Int) * (10340049757007300625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11431165551888173235170534700217973451648793422501642192701975879058837890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F04AtanP3 * (q11EdgeS000G011082F04AtanDown ^ 2)) = N3.frac (11431165551888173235170534700217973451648793422501642192701975879058837890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11431165551888173235170534700217973451648793422501642192701975879058837890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11431165551888173235170534700217973451648793422501642192701975879058837890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F04AtanP3 * (q11EdgeS000G011082F04AtanDown ^ 2)) = q11EdgeS000G011082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F04AtanDown ^ 2) 3 q11EdgeS000G011082F04AtanP3 q11EdgeS000G011082F04AtanP4 q11EdgeS000G011082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e5849d77ec8d7903 : q11EdgeS000G011082F04AtanP5 = N3.frac (118198820587111531204506244775273941120649336520111747159229163913215292982311477756500244140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G011082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F04AtanP5_exact : (q11EdgeS000G011082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G011082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G011082F04AtanP5 = N3.frac (118198820587111531204506244775273941120649336520111747159229163913215292982311477756500244140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e5849d77ec8d7903
  have hBridge2 : q11EdgeS000G011082F04AtanP4 = N3.frac (11431165551888173235170534700217973451648793422501642192701975879058837890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a4ac88b961de698b
  have hBridge3 : q11EdgeS000G011082F04AtanDown = N3.frac (3215594775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3215594775 : Int) * (3215594775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10340049757007300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F04AtanDown ^ 2) = (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) := pow_two q11EdgeS000G011082F04AtanDown
  have hBridge10 : (q11EdgeS000G011082F04AtanDown ^ 2) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11431165551888173235170534700217973451648793422501642192701975879058837890625 : Int) * (10340049757007300625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (118198820587111531204506244775273941120649336520111747159229163913215292982311477756500244140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F04AtanP4 * (q11EdgeS000G011082F04AtanDown ^ 2)) = N3.frac (118198820587111531204506244775273941120649336520111747159229163913215292982311477756500244140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118198820587111531204506244775273941120649336520111747159229163913215292982311477756500244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (118198820587111531204506244775273941120649336520111747159229163913215292982311477756500244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F04AtanP4 * (q11EdgeS000G011082F04AtanDown ^ 2)) = q11EdgeS000G011082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F04AtanDown ^ 2) 4 q11EdgeS000G011082F04AtanP4 q11EdgeS000G011082F04AtanP5 q11EdgeS000G011082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_577a4683f3934111 : q11EdgeS000G011082F04AtanP6 = N3.frac (1222181686090312110827601494716053732896264964083386637389065097452259306705227518272740242329006254673004150390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G011082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F04AtanP6_exact : (q11EdgeS000G011082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G011082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G011082F04AtanP6 = N3.frac (1222181686090312110827601494716053732896264964083386637389065097452259306705227518272740242329006254673004150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_577a4683f3934111
  have hBridge2 : q11EdgeS000G011082F04AtanP5 = N3.frac (118198820587111531204506244775273941120649336520111747159229163913215292982311477756500244140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e5849d77ec8d7903
  have hBridge3 : q11EdgeS000G011082F04AtanDown = N3.frac (3215594775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3215594775 : Int) * (3215594775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10340049757007300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F04AtanDown ^ 2) = (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanDown) := pow_two q11EdgeS000G011082F04AtanDown
  have hBridge10 : (q11EdgeS000G011082F04AtanDown ^ 2) = N3.frac (10340049757007300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118198820587111531204506244775273941120649336520111747159229163913215292982311477756500244140625 : Int) * (10340049757007300625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1222181686090312110827601494716053732896264964083386637389065097452259306705227518272740242329006254673004150390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F04AtanP5 * (q11EdgeS000G011082F04AtanDown ^ 2)) = N3.frac (1222181686090312110827601494716053732896264964083386637389065097452259306705227518272740242329006254673004150390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1222181686090312110827601494716053732896264964083386637389065097452259306705227518272740242329006254673004150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1222181686090312110827601494716053732896264964083386637389065097452259306705227518272740242329006254673004150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F04AtanP5 * (q11EdgeS000G011082F04AtanDown ^ 2)) = q11EdgeS000G011082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F04AtanDown ^ 2) 5 q11EdgeS000G011082F04AtanP5 q11EdgeS000G011082F04AtanP6 q11EdgeS000G011082F04AtanP5_exact hBridge19
def q11EdgeS000G011082F04AtanSeries : QI := ⟨((10048287957686495432882339127213730588977331968679790398390205687692346121789150849859886565888042820848499916168989562707689844075592298514640413334880033525 : Rat) / (1001 * 2 ^ 520)), ((10048287960811365731748647350827314642321050916195598393466839244106148791560418363931737888623372592044197692919209703004635343090829922217458595752160093451 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G011082F04AtanShifted : QI := ⟨((10048287957686495432882339127213730588977331968679790398390205687692346121789150849859886565888042820848499916168989562707689844075592298514640413334880033525 : Rat) / (1001 * 2 ^ 520)), ((10048287960811365731748647350827314642321050916195598393466839244106148791560418363931737888623372592044197692919209703004635343090829922217458595752160093451 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G011082F04AtanPositive : QI := ⟨((513738897883914160899066218033978465111685693808208118642025809062843079789571885796611124032689240833034404116299700475497344351577659331928267608756243880582795528688531173 : Rat) / (95462799072265625 * 2 ^ 520)), ((513738897884212171755317502096181913871249704971654258408842272094137180022342892602096246059055280494597552927402139417846552183749330099802099925859302787239725165243107611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G011082F04AtanValue : QI := ⟨((861946620285 : Rat) / 549755813888), ((430973310143 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_e0c5e0c45cb35a97 : q11EdgeS000G011082F04AtanSeries.lo = N3.frac (10048287957686495432882339127213730588977331968679790398390205687692346121789150849859886565888042820848499916168989562707689844075592298514640413334880033525) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba050c4eec669816 : q11EdgeS000G011082F04AtanSeries.hi = N3.frac (10048287960811365731748647350827314642321050916195598393466839244106148791560418363931737888623372592044197692919209703004635343090829922217458595752160093451) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F04AtanSeries_exact : atser q11EdgeS000G011082F04AtanRatio = q11EdgeS000G011082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G011082F04AtanRatio q11EdgeS000G011082F04AtanDown q11EdgeS000G011082F04AtanUp q11EdgeS000G011082F04AtanH0 q11EdgeS000G011082F04AtanP6 q11EdgeS000G011082F04AtanSeries
    q11EdgeS000G011082F04AtanDown_exact q11EdgeS000G011082F04AtanUp_exact q11EdgeS000G011082F04AtanH0_exact q11EdgeS000G011082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F04AtanDown = N3.frac (3215594775) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G011082F04AtanUp = N3.frac (401949347) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G011082F04AtanH0 = N3.frac (198832673736153804296164694169667861177412419367702481383190038263145921539514576043611313218664721240284038574171690565577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0bf7b93b7cf24d4f
  have hBridge7 : q11EdgeS000G011082F04AtanP6 = N3.frac (1222181686090312110827601494716053732896264964083386637389065097452259306705227518272740242329006254673004150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_577a4683f3934111
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (3215594775 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3215594775 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G011082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (3215594775 : Int) * (198832673736153804296164694169667861177412419367702481383190038263145921539514576043611313218664721240284038574171690565577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (639365306765255901691119743111456937887512723738892902890320659871022100365023026762176710916826710097088873955004938135586196060175 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanH0) = N3.frac (639365306765255901691119743111456937887512723738892902890320659871022100365023026762176710916826710097088873955004938135586196060175) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3215594775 : Int) * (1222181686090312110827601494716053732896264964083386637389065097452259306705227518272740242329006254673004150390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3930041043892697801696456292191132492120475235522100735493097369502350838586452072944040548165386343468831479549407958984375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanP6) = N3.frac (3930041043892697801696456292191132492120475235522100735493097369502350838586452072944040548165386343468831479549407958984375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3930041043892697801696456292191132492120475235522100735493097369502350838586452072944040548165386343468831479549407958984375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3930041043892697801696456292191132492120475235522100735493097369502350838586452072944040548165386343468831479549407958984375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanP6) / (13 : Rat)) = N3.frac (3930041043892697801696456292191132492120475235522100735493097369502350838586452072944040548165386343468831479549407958984375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((639365306765255901691119743111456937887512723738892902890320659871022100365023026762176710916826710097088873955004938135586196060175 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3930041043892697801696456292191132492120475235522100735493097369502350838586452072944040548165386343468831479549407958984375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (10048287957686495432882339127213730588977331968679790398390205687692346121789150849859886565888042820848499916168989562707689844075592298514640413334880033525 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanH0) - ((q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanP6) / (13 : Rat))) = N3.frac (10048287957686495432882339127213730588977331968679790398390205687692346121789150849859886565888042820848499916168989562707689844075592298514640413334880033525) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((639365306765255901691119743111456937887512723738892902890320659871022100365023026762176710916826710097088873955004938135586196060175 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3930041043892697801696456292191132492120475235522100735493097369502350838586452072944040548165386343468831479549407958984375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (10048287957686495432882339127214335815298091444141251652659203122096132674975421253373152502882946182877642229788222944952107313572486498562491022160563627275 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanH0) + ((q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanP6) / (13 : Rat))) = N3.frac (10048287957686495432882339127214335815298091444141251652659203122096132674975421253373152502882946182877642229788222944952107313572486498562491022160563627275) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((401949347 : Int) * 1099511627776 - (3215594775 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G011082F04AtanUp - q11EdgeS000G011082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((10048287957686495432882339127214335815298091444141251652659203122096132674975421253373152502882946182877642229788222944952107313572486498562491022160563627275 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (10048287960811365731748647350827314642321050916195598393466839244106148791560418363931737888623372592044197692919209703004635343090829922217458595752160093451 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanH0) + ((q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G011082F04AtanUp - q11EdgeS000G011082F04AtanDown)) = N3.frac (10048287960811365731748647350827314642321050916195598393466839244106148791560418363931737888623372592044197692919209703004635343090829922217458595752160093451) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G011082F04AtanSeries.lo = N3.frac (10048287957686495432882339127213730588977331968679790398390205687692346121789150849859886565888042820848499916168989562707689844075592298514640413334880033525) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0c5e0c45cb35a97
  have hBridge52 : q11EdgeS000G011082F04AtanSeries.hi = N3.frac (10048287960811365731748647350827314642321050916195598393466839244106148791560418363931737888623372592044197692919209703004635343090829922217458595752160093451) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba050c4eec669816
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (10048287957686495432882339127213730588977331968679790398390205687692346121789150849859886565888042820848499916168989562707689844075592298514640413334880033525 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (10048287957686495432882339127213730588977331968679790398390205687692346121789150849859886565888042820848499916168989562707689844075592298514640413334880033525 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanH0) - ((q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanP6) / (13 : Rat))) = q11EdgeS000G011082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (10048287960811365731748647350827314642321050916195598393466839244106148791560418363931737888623372592044197692919209703004635343090829922217458595752160093451 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (10048287960811365731748647350827314642321050916195598393466839244106148791560418363931737888623372592044197692919209703004635343090829922217458595752160093451 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanH0) + ((q11EdgeS000G011082F04AtanDown * q11EdgeS000G011082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G011082F04AtanUp - q11EdgeS000G011082F04AtanDown)) = q11EdgeS000G011082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_07f1688791e67844 : q11EdgeS000G011082F04AtanShifted.lo = N3.frac (10048287957686495432882339127213730588977331968679790398390205687692346121789150849859886565888042820848499916168989562707689844075592298514640413334880033525) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c48060843561020 : q11EdgeS000G011082F04AtanShifted.hi = N3.frac (10048287960811365731748647350827314642321050916195598393466839244106148791560418363931737888623372592044197692919209703004635343090829922217458595752160093451) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F04AtanShifted_exact : atanS q11EdgeS000G011082F04AtanReduced = q11EdgeS000G011082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G011082F04AtanReduced q11EdgeS000G011082F04AtanRatio q11EdgeS000G011082F04AtanIndex q11EdgeS000G011082F04AtanSeries q11EdgeS000G011082F04AtanShifted
    q11EdgeS000G011082F04AtanIndex_exact q11EdgeS000G011082F04AtanRatio_exact q11EdgeS000G011082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F04AtanSeries.lo = N3.frac (10048287957686495432882339127213730588977331968679790398390205687692346121789150849859886565888042820848499916168989562707689844075592298514640413334880033525) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0c5e0c45cb35a97
  have hBridge5 : q11EdgeS000G011082F04AtanSeries.hi = N3.frac (10048287960811365731748647350827314642321050916195598393466839244106148791560418363931737888623372592044197692919209703004635343090829922217458595752160093451) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba050c4eec669816
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (10048287957686495432882339127213730588977331968679790398390205687692346121789150849859886565888042820848499916168989562707689844075592298514640413334880033525 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (10048287957686495432882339127213730588977331968679790398390205687692346121789150849859886565888042820848499916168989562707689844075592298514640413334880033525 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G011082F04AtanSeries.lo) = N3.frac (10048287957686495432882339127213730588977331968679790398390205687692346121789150849859886565888042820848499916168989562707689844075592298514640413334880033525) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (10048287960811365731748647350827314642321050916195598393466839244106148791560418363931737888623372592044197692919209703004635343090829922217458595752160093451 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (10048287960811365731748647350827314642321050916195598393466839244106148791560418363931737888623372592044197692919209703004635343090829922217458595752160093451 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G011082F04AtanSeries.hi) = N3.frac (10048287960811365731748647350827314642321050916195598393466839244106148791560418363931737888623372592044197692919209703004635343090829922217458595752160093451) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G011082F04AtanShifted.lo = N3.frac (10048287957686495432882339127213730588977331968679790398390205687692346121789150849859886565888042820848499916168989562707689844075592298514640413334880033525) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07f1688791e67844
  have hBridge17 : q11EdgeS000G011082F04AtanShifted.hi = N3.frac (10048287960811365731748647350827314642321050916195598393466839244106148791560418363931737888623372592044197692919209703004635343090829922217458595752160093451) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c48060843561020
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (10048287957686495432882339127213730588977331968679790398390205687692346121789150849859886565888042820848499916168989562707689844075592298514640413334880033525 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (10048287957686495432882339127213730588977331968679790398390205687692346121789150849859886565888042820848499916168989562707689844075592298514640413334880033525 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G011082F04AtanSeries.lo) = q11EdgeS000G011082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (10048287960811365731748647350827314642321050916195598393466839244106148791560418363931737888623372592044197692919209703004635343090829922217458595752160093451 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (10048287960811365731748647350827314642321050916195598393466839244106148791560418363931737888623372592044197692919209703004635343090829922217458595752160093451 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G011082F04AtanSeries.hi) = q11EdgeS000G011082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G011082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b071068d14a629cc : q11EdgeS000G011082F04AtanPositive.lo = N3.frac (513738897883914160899066218033978465111685693808208118642025809062843079789571885796611124032689240833034404116299700475497344351577659331928267608756243880582795528688531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d87e1a0ed3ed95c : q11EdgeS000G011082F04AtanPositive.hi = N3.frac (513738897884212171755317502096181913871249704971654258408842272094137180022342892602096246059055280494597552927402139417846552183749330099802099925859302787239725165243107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F04AtanPositive_exact : atanP q11EdgeS000G011082F04AtanMagnitude = q11EdgeS000G011082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G011082F04AtanMagnitude q11EdgeS000G011082F04AtanReduced q11EdgeS000G011082F04AtanShifted q11EdgeS000G011082F04AtanPositive
    q11EdgeS000G011082F04AtanReduced_exact q11EdgeS000G011082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F04AtanMagnitude = N3.frac (8633423036003266236269) (25249019025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt7 : (1 : Int) * 25249019025000000000 < (8633423036003266236269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8608174016978266236268 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G011082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G011082F04AtanShifted.lo = N3.frac (10048287957686495432882339127213730588977331968679790398390205687692346121789150849859886565888042820848499916168989562707689844075592298514640413334880033525) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07f1688791e67844
  have hBridge24 : q11EdgeS000G011082F04AtanShifted.hi = N3.frac (10048287960811365731748647350827314642321050916195598393466839244106148791560418363931737888623372592044197692919209703004635343090829922217458595752160093451) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c48060843561020
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (10048287960811365731748647350827314642321050916195598393466839244106148791560418363931737888623372592044197692919209703004635343090829922217458595752160093451 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (513738897883914160899066218033978465111685693808208118642025809062843079789571885796611124032689240833034404116299700475497344351577659331928267608756243880582795528688531173 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082F04AtanShifted.hi) = N3.frac (513738897883914160899066218033978465111685693808208118642025809062843079789571885796611124032689240833034404116299700475497344351577659331928267608756243880582795528688531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (10048287957686495432882339127213730588977331968679790398390205687692346121789150849859886565888042820848499916168989562707689844075592298514640413334880033525 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (513738897884212171755317502096181913871249704971654258408842272094137180022342892602096246059055280494597552927402139417846552183749330099802099925859302787239725165243107611 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082F04AtanShifted.lo) = N3.frac (513738897884212171755317502096181913871249704971654258408842272094137180022342892602096246059055280494597552927402139417846552183749330099802099925859302787239725165243107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G011082F04AtanPositive.lo = N3.frac (513738897883914160899066218033978465111685693808208118642025809062843079789571885796611124032689240833034404116299700475497344351577659331928267608756243880582795528688531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b071068d14a629cc
  have hBridge46 : q11EdgeS000G011082F04AtanPositive.hi = N3.frac (513738897884212171755317502096181913871249704971654258408842272094137180022342892602096246059055280494597552927402139417846552183749330099802099925859302787239725165243107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d87e1a0ed3ed95c
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (513738897883914160899066218033978465111685693808208118642025809062843079789571885796611124032689240833034404116299700475497344351577659331928267608756243880582795528688531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (513738897883914160899066218033978465111685693808208118642025809062843079789571885796611124032689240833034404116299700475497344351577659331928267608756243880582795528688531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082F04AtanShifted.hi) = q11EdgeS000G011082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (513738897884212171755317502096181913871249704971654258408842272094137180022342892602096246059055280494597552927402139417846552183749330099802099925859302787239725165243107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (513738897884212171755317502096181913871249704971654258408842272094137180022342892602096246059055280494597552927402139417846552183749330099802099925859302787239725165243107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082F04AtanShifted.lo) = q11EdgeS000G011082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G011082F04AtanValue_exact : atanI q11EdgeS000G011082F04AtanArgument = q11EdgeS000G011082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G011082F04AtanArgument q11EdgeS000G011082F04AtanMagnitude q11EdgeS000G011082F04AtanPositive q11EdgeS000G011082F04AtanValue
    q11EdgeS000G011082F04AtanMagnitude_exact q11EdgeS000G011082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F04AtanArgument = N3.frac (8633423036003266236269) (25249019025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt7 : (0 : Int) * 25249019025000000000 ≤ (8633423036003266236269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8633423036003266236269 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G011082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082F04AtanPositive.lo = N3.frac (513738897883914160899066218033978465111685693808208118642025809062843079789571885796611124032689240833034404116299700475497344351577659331928267608756243880582795528688531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b071068d14a629cc
  have hBridge10 : q11EdgeS000G011082F04AtanPositive.hi = N3.frac (513738897884212171755317502096181913871249704971654258408842272094137180022342892602096246059055280494597552927402139417846552183749330099802099925859302787239725165243107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d87e1a0ed3ed95c
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1723893240570 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (513738897883914160899066218033978465111685693808208118642025809062843079789571885796611124032689240833034404116299700475497344351577659331928267608756243880582795528688531173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 172728882809989788814586964393614119121732895619045121973012300496893247652197416070753419881077809935774926327499733890604791158324914058620921230378039288901416527748661248 rfl
  have hInt13 : (513738897883914160899066218033978465111685693808208118642025809062843079789571885796611124032689240833034404116299700475497344351577659331928267608756243880582795528688531173 : Int) * 1099511627776 < ((1723893240570 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 154937517040414012373733324258828556015152973189865663454265165449529745367910506873061916360745196195028830753669029217417856221918213786017264381318498311098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G011082F04AtanPositive.lo) = N3.frac (1723893240570) 1099511627776 := root129_rdn_cert (1723893240570 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1723893240572 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (513738897884212171755317502096181913871249704971654258408842272094137180022342892602096246059055280494597552927402139417846552183749330099802099925859302787239725165243107611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 172728884611354872149746258650405406373347751526108673518838209269820446389409817686653941931128693716332951832360295757784090836595003787240838825857048767319828135344603135 rfl
  have hInt17 : (513738897884212171755317502096181913871249704971654258408842272094137180022342892602096246059055280494597552927402139417846552183749330099802099925859302787239725165243107611 : Int) * 1099511627776 ≤ (1723893240572 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 154937515239048929038574030002037268763538117282802111908439256676602546630698105257161394310694312414470805248808467350238556543648124057397346785839488832680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G011082F04AtanPositive.hi) = N3.frac (1723893240572) 1099511627776 := root129_rup_cert (1723893240572 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G011082F04AtanValue.lo = N3.frac (861946620285) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G011082F04AtanValue.hi = N3.frac (430973310143) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1723893240570 : Int) * 549755813888 = (861946620285 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G011082F04AtanPositive.lo) = q11EdgeS000G011082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1723893240572 : Int) * 274877906944 = (430973310143 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G011082F04AtanPositive.hi) = q11EdgeS000G011082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G011082F04 : EV := ⟨⟨((111173938935 : Rat) / 17179869184), ((3557566046031 : Rat) / 549755813888)⟩, ⟨((4249445304981 : Rat) / 2199023255552), ((4249445305045 : Rat) / 2199023255552)⟩, ⟨((861946620285 : Rat) / 549755813888), ((430973310143 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G011082F04AtU_exact : edge q11EdgeS000G011082F04U q11EdgeS000G011082Y = q11EdgeS000G011082F04 := by
  refine q11Edge082_exact q11EdgeS000G011082F04U q11EdgeS000G011082Y q11EdgeS000G011082F04LogArgument q11EdgeS000G011082F04AtanArgument q11EdgeS000G011082F04LogValue q11EdgeS000G011082F04AtanValue q11EdgeS000G011082F04
    q11EdgeS000G011082F04LogArgument_exact q11EdgeS000G011082F04AtanArgument_exact q11EdgeS000G011082F04LogValue_exact q11EdgeS000G011082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F04U = N3.frac (8633423036003266236269) (1250097254127377405000) := rfl
  have hBridge5 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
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
  have hInt17 : 0 < (1250097254127377405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250097254127377404999 rfl
  have hInt18 : (0 : Int) * 1250097254127377405000 ≤ (8633423036003266236269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8633423036003266236269 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G011082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250019450825475481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250019450825475480 rfl
  have hInt22 : (0 : Int) * 250019450825475481 ≤ (5049803805000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5049803805000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G011082F04LogValue.lo = N3.frac (4249445304981) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G011082F04LogValue.hi = N3.frac (4249445305045) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4249445304981 : Int) * (2199023255552 : Int) = (4249445304981 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F04LogValue.lo) = N3.frac (4249445304981) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4249445305045 : Int) * (2199023255552 : Int) = (4249445305045 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F04LogValue.hi) = N3.frac (4249445305045) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G011082F04AtanValue.lo = N3.frac (861946620285) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G011082F04AtanValue.hi = N3.frac (430973310143) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4249445304981 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050422049429 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F04LogValue.lo) - (1 : Rat)) = N3.frac (2050422049429) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8633423036003266236269 : Int) * (2050422049429 : Int) * (2748992933527801330034865602560000 : Int) = (17702160955069356409308602310540401 : Int) * 1250097254127377405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F04LogValue.lo) - (1 : Rat))) = N3.frac (17702160955069356409308602310540401) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147650729318594789089738752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5049803805000000 : Int) * (861946620285 : Int) * (2147650729318594789089738752 : Int) = (68010333169095049756640625 : Int) * 250019450825475481 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G011082Y * q11EdgeS000G011082F04AtanValue.lo) = N3.frac (68010333169095049756640625) (2147650729318594789089738752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147650729318594789089738752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((17702160955069356409308602310540401 : Int) * 2147650729318594789089738752 + (68010333169095049756640625 : Int) * 2748992933527801330034865602560000) * (2748992933527801330034865602560000 : Int) = (17789214181525798072997102310540401 : Int) * 2748992933527801330034865602560000 * 2147650729318594789089738752 := rfl
  have hBridge57 : ((q11EdgeS000G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F04AtanValue.lo)) = N3.frac (17789214181525798072997102310540401) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4249445305045 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050422049493 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F04LogValue.hi) - (1 : Rat)) = N3.frac (2050422049493) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8633423036003266236269 : Int) * (2050422049493 : Int) * (2748992933527801330034865602560000 : Int) = (17702160955621895483612811349661617 : Int) * 1250097254127377405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F04LogValue.hi) - (1 : Rat))) = N3.frac (17702160955621895483612811349661617) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073825364659297394544869376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5049803805000000 : Int) * (430973310143 : Int) * (1073825364659297394544869376 : Int) = (34005166584586976470546875 : Int) * 250019450825475481 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G011082Y * q11EdgeS000G011082F04AtanValue.hi) = N3.frac (34005166584586976470546875) (1073825364659297394544869376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073825364659297394544869376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((17702160955621895483612811349661617 : Int) * 1073825364659297394544869376 + (34005166584586976470546875 : Int) * 2748992933527801330034865602560000) * (2748992933527801330034865602560000 : Int) = (17789214182078438143377411349661617 : Int) * 2748992933527801330034865602560000 * 1073825364659297394544869376 := rfl
  have hBridge77 : ((q11EdgeS000G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F04AtanValue.hi)) = N3.frac (17789214182078438143377411349661617) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748992933527801330034865602560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7115132091840 : Int) * 2748992933527801330034865602560000 ≤ (17789214181525798072997102310540401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 290638411620517517492086611378176 rfl
  have hInt80 : (17789214181525798072997102310540401 : Int) * 1099511627776 < ((7115132091840 : Int)+1) * 2748992933527801330034865602560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2458354521907283812542778991181823 rfl
  have hBridge81 : (rdn ((q11EdgeS000G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F04AtanValue.lo))) = N3.frac (7115132091840) 1099511627776 := root129_rdn_cert (7115132091840 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748992933527801330034865602560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7115132092062 : Int)-1) * 2748992933527801330034865602560000 < (17789214182078438143377411349661617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397383460073218561881457182113791 rfl
  have hInt84 : (17789214182078438143377411349661617 : Int) * 1099511627776 ≤ (7115132092062 : Int) * 2748992933527801330034865602560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2351609473454582768153408420446208 rfl
  have hBridge85 : (rup ((q11EdgeS000G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F04AtanValue.hi))) = N3.frac (7115132092062) 1099511627776 := root129_rup_cert (7115132092062 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G011082F04.g.lo = N3.frac (111173938935) (17179869184) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7115132091840 : Int) * 17179869184 = (111173938935 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F04AtanValue.lo))) = q11EdgeS000G011082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G011082F04.g.hi = N3.frac (3557566046031) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7115132092062 : Int) * 549755813888 = (3557566046031 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F04AtanValue.hi))) = q11EdgeS000G011082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G011082F04.l.lo = N3.frac (4249445304981) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4249445304981 : Int) * 2199023255552 = (4249445304981 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F04LogValue.lo) = q11EdgeS000G011082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G011082F04.l.hi = N3.frac (4249445305045) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4249445305045 : Int) * 2199023255552 = (4249445305045 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F04LogValue.hi) = q11EdgeS000G011082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G011082F04.a.lo = N3.frac (861946620285) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (861946620285 : Int) * 549755813888 = (861946620285 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G011082F04AtanValue.lo = q11EdgeS000G011082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G011082F04.a.hi = N3.frac (430973310143) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (430973310143 : Int) * 274877906944 = (430973310143 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G011082F04AtanValue.hi = q11EdgeS000G011082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G011082F04_exact : edge (q11EdgeS000G011082X + frequencyEdge 4) q11EdgeS000G011082Y = q11EdgeS000G011082F04 := by
  rw [q11EdgeS000G011082F04U_exact]
  exact q11EdgeS000G011082F04AtU_exact

end Li2Lean.P0.Q11Data
end
