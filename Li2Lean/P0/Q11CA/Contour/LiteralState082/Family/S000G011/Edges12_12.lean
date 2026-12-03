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
def q11EdgeS000G011082F03U : Rat := ((7383325781875888831269 : Rat) / 1250097254127377405000)
def q11EdgeS000G011082F03LogArgument : Rat := ((54514137114274929952114539536919774752150361 : Rat) / 1562743144776808804440516743304534025000000)
def q11EdgeS000G011082F03AtanArgument : Rat := ((2461108593958629610423 : Rat) / 8416339675000000000)
theorem q11EdgeS000G011082F03U_exact : q11EdgeS000G011082X + frequencyEdge 3 = q11EdgeS000G011082F03U := by
  have hBridge1 : q11EdgeS000G011082X = N3.frac (3007985392430067913769) (1250097254127377405000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007985392430067913769 : Int) * 2 + (7 : Int) * 1250097254127377405000) * (1250097254127377405000 : Int) = (7383325781875888831269 : Int) * 1250097254127377405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G011082X + frequencyEdge 3) = N3.frac (7383325781875888831269) (1250097254127377405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G011082F03U = N3.frac (7383325781875888831269) (1250097254127377405000) := rfl
  have hInt9 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7383325781875888831269 : Int) * 1250097254127377405000 = (7383325781875888831269 : Int) * 1250097254127377405000 := rfl
  have hBridge12 : (q11EdgeS000G011082X + frequencyEdge 3) = q11EdgeS000G011082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G011082F03LogArgument_exact : q11EdgeS000G011082F03U ^ 2 + q11EdgeS000G011082Y ^ 2 = q11EdgeS000G011082F03LogArgument := by
  have hBridge1 : q11EdgeS000G011082F03U = N3.frac (7383325781875888831269) (1250097254127377405000) := rfl
  have hInt2 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7383325781875888831269 : Int) * (7383325781875888831269 : Int) * (1562743144776808804440516743304534025000000 : Int) = (54513499601313205140163914536919774752150361 : Int) * 1250097254127377405000 * 1250097254127377405000 := rfl
  have hBridge6 : (q11EdgeS000G011082F03U * q11EdgeS000G011082F03U) = N3.frac (54513499601313205140163914536919774752150361) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F03U ^ 2) = (q11EdgeS000G011082F03U * q11EdgeS000G011082F03U) := pow_two q11EdgeS000G011082F03U
  have hBridge8 : (q11EdgeS000G011082F03U ^ 2) = N3.frac (54513499601313205140163914536919774752150361) (1562743144776808804440516743304534025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((54513499601313205140163914536919774752150361 : Int) * 62509725791072352177620669732181361 + (25500518468992478025000000000000 : Int) * 1562743144776808804440516743304534025000000) * (1562743144776808804440516743304534025000000 : Int) = (54514137114274929952114539536919774752150361 : Int) * 1562743144776808804440516743304534025000000 * 62509725791072352177620669732181361 := rfl
  have hBridge21 : ((q11EdgeS000G011082F03U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = N3.frac (54514137114274929952114539536919774752150361) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G011082F03LogArgument = N3.frac (54514137114274929952114539536919774752150361) (1562743144776808804440516743304534025000000) := rfl
  have hInt23 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54514137114274929952114539536919774752150361 : Int) * 1562743144776808804440516743304534025000000 = (54514137114274929952114539536919774752150361 : Int) * 1562743144776808804440516743304534025000000 := rfl
  have hBridge26 : ((q11EdgeS000G011082F03U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = q11EdgeS000G011082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G011082F03AtanArgument_exact : q11EdgeS000G011082F03U / q11EdgeS000G011082Y = q11EdgeS000G011082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G011082F03U = N3.frac (7383325781875888831269) (1250097254127377405000) := rfl
  have hBridge2 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5049803805000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7383325781875888831269 : Int) * 250019450825475481 * (8416339675000000000 : Int) = (2461108593958629610423 : Int) * 1250097254127377405000 * (5049803805000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G011082F03U / q11EdgeS000G011082Y) = N3.frac (2461108593958629610423) (8416339675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G011082F03AtanArgument = N3.frac (2461108593958629610423) (8416339675000000000) := rfl
  have hInt10 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2461108593958629610423 : Int) * 8416339675000000000 = (2461108593958629610423 : Int) * 8416339675000000000 := rfl
  have hBridge13 : (q11EdgeS000G011082F03U / q11EdgeS000G011082Y) = q11EdgeS000G011082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G011082F03LogK : Int := 5
def q11EdgeS000G011082F03LogDown : Rat := ((599296018307 : Rat) / 549755813888)
def q11EdgeS000G011082F03LogUp : Rat := ((1198592036615 : Rat) / 1099511627776)
def q11EdgeS000G011082F03LogY : Rat := ((49540204419 : Rat) / 1149051832195)
theorem q11EdgeS000G011082F03LogK_exact : logRed q11EdgeS000G011082F03LogArgument = q11EdgeS000G011082F03LogK := by
  have hBridge1 : q11EdgeS000G011082F03LogArgument = N3.frac (54514137114274929952114539536919774752150361) (1562743144776808804440516743304534025000000) := rfl
  have hInt2 : (1562743144776808804440516743304534025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-491676576371547512450397656028906191116759 : Int) * 54514137114274929952114539536919774752150361 + (17151458568083410062300256829440825327899091 : Int) * 1562743144776808804440516743304534025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G011082F03LogArgument.num = (54514137114274929952114539536919774752150361 : Int) ∧ q11EdgeS000G011082F03LogArgument.den = (1562743144776808804440516743304534025000000 : Nat) := N3.canonical hInt2 (-491676576371547512450397656028906191116759) (17151458568083410062300256829440825327899091) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 54514137114274929952114539536919774752150361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54514137114274929952114539536919774752150361 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54514137114274929952114539536919774752150361 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (54514137114274929952114539536919774752150361 : Int) * 1 * (50007780632857881742096535785745088800000000 : Int) = (54514137114274929952114539536919774752150361 : Int) * 1562743144776808804440516743304534025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G011082F03LogArgument / pow2z (5 : Int)) = N3.frac (54514137114274929952114539536919774752150361) (50007780632857881742096535785745088800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50007780632857881742096535785745088800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50007780632857881742096535785745088799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54514137114274929952114539536919774752150361 : Int) * 3 ≤ (4 : Int) * 50007780632857881742096535785745088800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36488711188606737112042524532221030943548917 rfl
  have hBridge42 : (q11EdgeS000G011082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50007780632857881742096535785745088800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50007780632857881742096535785745088799999999 rfl
  have hInt45 : (2 : Int) * 50007780632857881742096535785745088800000000 ≤ (54514137114274929952114539536919774752150361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63526850077109026372150547039269146656451083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G011082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G011082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G011082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54514137114274929952114539536919774752150361 : Int) - (Nat.log2 1562743144776808804440516743304534025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G011082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G011082F03LogDown_exact : rdn (q11EdgeS000G011082F03LogArgument / pow2z q11EdgeS000G011082F03LogK) = q11EdgeS000G011082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G011082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G011082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F03LogArgument = N3.frac (54514137114274929952114539536919774752150361) (1562743144776808804440516743304534025000000) := rfl
  have hInt10 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50007780632857881742096535785745088800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54514137114274929952114539536919774752150361 : Int) * 1 * (50007780632857881742096535785745088800000000 : Int) = (54514137114274929952114539536919774752150361 : Int) * 1562743144776808804440516743304534025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F03LogArgument / pow2z q11EdgeS000G011082F03LogK) = N3.frac (54514137114274929952114539536919774752150361) (50007780632857881742096535785745088800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50007780632857881742096535785745088800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198592036614 : Int) * 50007780632857881742096535785745088800000000 ≤ (54514137114274929952114539536919774752150361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37209273156381973805032052619829056216027136 rfl
  have hInt18 : (54514137114274929952114539536919774752150361 : Int) * 1099511627776 < ((1198592036614 : Int)+1) * 50007780632857881742096535785745088800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12798507476475907937064483165916032583972863 rfl
  have hBridge19 : (rdn (q11EdgeS000G011082F03LogArgument / pow2z q11EdgeS000G011082F03LogK)) = N3.frac (1198592036614) 1099511627776 := root129_rdn_cert (1198592036614 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082F03LogDown = N3.frac (599296018307) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198592036614 : Int) * 549755813888 = (599296018307 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G011082F03LogArgument / pow2z q11EdgeS000G011082F03LogK)) = q11EdgeS000G011082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082F03LogUp_exact : rup (q11EdgeS000G011082F03LogArgument / pow2z q11EdgeS000G011082F03LogK) = q11EdgeS000G011082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G011082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G011082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F03LogArgument = N3.frac (54514137114274929952114539536919774752150361) (1562743144776808804440516743304534025000000) := rfl
  have hInt10 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50007780632857881742096535785745088800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54514137114274929952114539536919774752150361 : Int) * 1 * (50007780632857881742096535785745088800000000 : Int) = (54514137114274929952114539536919774752150361 : Int) * 1562743144776808804440516743304534025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F03LogArgument / pow2z q11EdgeS000G011082F03LogK) = N3.frac (54514137114274929952114539536919774752150361) (50007780632857881742096535785745088800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50007780632857881742096535785745088800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198592036615 : Int)-1) * 50007780632857881742096535785745088800000000 < (54514137114274929952114539536919774752150361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37209273156381973805032052619829056216027135 rfl
  have hInt18 : (54514137114274929952114539536919774752150361 : Int) * 1099511627776 ≤ (1198592036615 : Int) * 50007780632857881742096535785745088800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12798507476475907937064483165916032583972864 rfl
  have hBridge19 : (rup (q11EdgeS000G011082F03LogArgument / pow2z q11EdgeS000G011082F03LogK)) = N3.frac (1198592036615) 1099511627776 := root129_rup_cert (1198592036615 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082F03LogUp = N3.frac (1198592036615) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198592036615 : Int) * 1099511627776 = (1198592036615 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G011082F03LogArgument / pow2z q11EdgeS000G011082F03LogK)) = q11EdgeS000G011082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082F03LogY_exact : logCoordinate q11EdgeS000G011082F03LogDown = q11EdgeS000G011082F03LogY := by
  have hBridge1 : q11EdgeS000G011082F03LogDown = N3.frac (599296018307) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((599296018307 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (49540204419 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G011082F03LogDown - (1 : Rat)) = N3.frac (49540204419) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((599296018307 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1149051832195 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G011082F03LogDown + (1 : Rat)) = N3.frac (1149051832195) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49540204419 : Int) * 549755813888 * (1149051832195 : Int) = (49540204419 : Int) * 549755813888 * (1149051832195 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G011082F03LogDown - (1 : Rat)) / (q11EdgeS000G011082F03LogDown + (1 : Rat))) = N3.frac (49540204419) (1149051832195) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G011082F03LogDown = ((q11EdgeS000G011082F03LogDown - (1 : Rat)) / (q11EdgeS000G011082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G011082F03LogDown = N3.frac (49540204419) (1149051832195) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G011082F03LogY = N3.frac (49540204419) (1149051832195) := rfl
  have hInt23 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49540204419 : Int) * 1149051832195 = (49540204419 : Int) * 1149051832195 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G011082F03LogDown = q11EdgeS000G011082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G011082F03LogH0 : Rat := ((309140730665223995825017634674098341539190370056263415567088273274947147656414231004753953398819792060903220439952569159932 : Rat) / 308949090404467388793482609427307017366138659671691265281280382903034464489101341233008892062183031192242601340871845703125)
def q11EdgeS000G011082F03LogH1 : Rat := ((234256914790576671116835823186930466879148290285411665642454612113825232445912147247541896303157261 : Rat) / 701986784900080682683004946893955900540946644703586742228147175437594779829824054849796968715234375)
def q11EdgeS000G011082F03LogH2 : Rat := ((35492411942847718908554567518765025383328527193206188983475807898825588192 : Rat) / 177226410966721414393666513383742737772002986519258330119294957396137453125)
def q11EdgeS000G011082F03LogH3 : Rat := ((19203462553465562371955820536070492428887541190247 : Rat) / 134229880475382247093104429452128964683585242348125)
def q11EdgeS000G011082F03LogH4 : Rat := ((14545609330462437587846324 : Rat) / 130711691193997957413284475)
def q11EdgeS000G011082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082F03LogP1 : Rat := ((2454231853876307127561 : Rat) / 1320320113070686438518025)
def q11EdgeS000G011082F03LogP2 : Rat := ((6023253992581135340710194982880210725808721 : Rat) / 1743245200978990221988369213664012528358249900625)
def q11EdgeS000G011082F03LogP3 : Rat := ((14782461812580268444884067683479336877828003295073836268233259481 : Rat) / 2301641700866511875242422251736918672363675149600757534016817628521265625)
def q11EdgeS000G011082F03LogP4 : Rat := ((36279588659144587585987642375685556230246340175865682512518914013904759421119479655841 : Rat) / 3038903830736280011614740029843964937406695431617258624364273486742834544717853051297822375390625)
def q11EdgeS000G011082F03LogP5 : Rat := ((89038522132802268713068873445636894795772701904566897778754717856993384441821296431898424079566003565733801 : Rat) / 4012325849408667386928345576978013212547255320411574873782862115623824214144173262766349247560818586912241575855478515625)
def q11EdgeS000G011082F03LogP6 : Rat := ((218521177240393915598751426064641375670099590728748972829461707378926321004231317332912565232087098826222593633159723801476389361 : Rat) / 5297554519167689731957156157147318036489071938311599423567184105118082834300930469669277296068791580063063641757516289497016787012592851806640625)
theorem q11EdgeS000G011082F03LogH6_exact : hsum (q11EdgeS000G011082F03LogY ^ 2) 6 0 = q11EdgeS000G011082F03LogH6 := by
  have hBridge1 : q11EdgeS000G011082F03LogY = N3.frac (49540204419) (1149051832195) := rfl
  have hInt2 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49540204419 : Int) * (49540204419 : Int) * (1320320113070686438518025 : Int) = (2454231853876307127561 : Int) * 1149051832195 * 1149051832195 := rfl
  have hBridge6 : (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) = N3.frac (2454231853876307127561) (1320320113070686438518025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F03LogY ^ 2) = (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) := pow_two q11EdgeS000G011082F03LogY
  have hBridge8 : (q11EdgeS000G011082F03LogY ^ 2) = N3.frac (2454231853876307127561) (1320320113070686438518025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G011082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G011082F03LogH5_exact : hsum (q11EdgeS000G011082F03LogY ^ 2) 5 1 = q11EdgeS000G011082F03LogH5 := by
  have hBridge1 : q11EdgeS000G011082F03LogY = N3.frac (49540204419) (1149051832195) := rfl
  have hInt2 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49540204419 : Int) * (49540204419 : Int) * (1320320113070686438518025 : Int) = (2454231853876307127561 : Int) * 1149051832195 * 1149051832195 := rfl
  have hBridge6 : (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) = N3.frac (2454231853876307127561) (1320320113070686438518025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F03LogY ^ 2) = (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) := pow_two q11EdgeS000G011082F03LogY
  have hBridge8 : (q11EdgeS000G011082F03LogY ^ 2) = N3.frac (2454231853876307127561) (1320320113070686438518025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2454231853876307127561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1320320113070686438518025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G011082F03LogY ^ 2) * q11EdgeS000G011082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082F03LogY ^ 2) * q11EdgeS000G011082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082F03LogY ^ 2) * q11EdgeS000G011082F03LogH6)) = q11EdgeS000G011082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F03LogY ^ 2) 5 0 q11EdgeS000G011082F03LogH6 q11EdgeS000G011082F03LogH5 q11EdgeS000G011082F03LogH6_exact hBridge32
theorem q11EdgeS000G011082F03LogH4_exact : hsum (q11EdgeS000G011082F03LogY ^ 2) 4 2 = q11EdgeS000G011082F03LogH4 := by
  have hBridge1 : q11EdgeS000G011082F03LogY = N3.frac (49540204419) (1149051832195) := rfl
  have hInt2 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49540204419 : Int) * (49540204419 : Int) * (1320320113070686438518025 : Int) = (2454231853876307127561 : Int) * 1149051832195 * 1149051832195 := rfl
  have hBridge6 : (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) = N3.frac (2454231853876307127561) (1320320113070686438518025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F03LogY ^ 2) = (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) := pow_two q11EdgeS000G011082F03LogY
  have hBridge8 : (q11EdgeS000G011082F03LogY ^ 2) = N3.frac (2454231853876307127561) (1320320113070686438518025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F03LogH4 = N3.frac (14545609330462437587846324) (130711691193997957413284475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14523521243777550823698275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2454231853876307127561 : Int) * (1 : Int) * (14523521243777550823698275 : Int) = (2454231853876307127561 : Int) * 1320320113070686438518025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G011082F03LogY ^ 2) * q11EdgeS000G011082F03LogH5) = N3.frac (2454231853876307127561) (14523521243777550823698275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14523521243777550823698275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130711691193997957413284475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14523521243777550823698275 + (2454231853876307127561 : Int) * 9) * (130711691193997957413284475 : Int) = (14545609330462437587846324 : Int) * 9 * 14523521243777550823698275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082F03LogY ^ 2) * q11EdgeS000G011082F03LogH5)) = N3.frac (14545609330462437587846324) (130711691193997957413284475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130711691193997957413284475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130711691193997957413284475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14545609330462437587846324 : Int) * 130711691193997957413284475 = (14545609330462437587846324 : Int) * 130711691193997957413284475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082F03LogY ^ 2) * q11EdgeS000G011082F03LogH5)) = q11EdgeS000G011082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F03LogY ^ 2) 4 1 q11EdgeS000G011082F03LogH5 q11EdgeS000G011082F03LogH4 q11EdgeS000G011082F03LogH5_exact hBridge32
theorem q11EdgeS000G011082F03LogH3_exact : hsum (q11EdgeS000G011082F03LogY ^ 2) 3 3 = q11EdgeS000G011082F03LogH3 := by
  have hBridge1 : q11EdgeS000G011082F03LogY = N3.frac (49540204419) (1149051832195) := rfl
  have hInt2 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49540204419 : Int) * (49540204419 : Int) * (1320320113070686438518025 : Int) = (2454231853876307127561 : Int) * 1149051832195 * 1149051832195 := rfl
  have hBridge6 : (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) = N3.frac (2454231853876307127561) (1320320113070686438518025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F03LogY ^ 2) = (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) := pow_two q11EdgeS000G011082F03LogY
  have hBridge8 : (q11EdgeS000G011082F03LogY ^ 2) = N3.frac (2454231853876307127561) (1320320113070686438518025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F03LogH3 = N3.frac (19203462553465562371955820536070492428887541190247) (134229880475382247093104429452128964683585242348125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F03LogH4 = N3.frac (14545609330462437587846324) (130711691193997957413284475) := rfl
  have hInt19 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130711691193997957413284475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19175697210768892441872061350304137811940748906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2454231853876307127561 : Int) * (14545609330462437587846324 : Int) * (19175697210768892441872061350304137811940748906875 : Int) = (3966477528095704297679883680907802420970326196 : Int) * 1320320113070686438518025 * 130711691193997957413284475 := rfl
  have hBridge23 : ((q11EdgeS000G011082F03LogY ^ 2) * q11EdgeS000G011082F03LogH4) = N3.frac (3966477528095704297679883680907802420970326196) (19175697210768892441872061350304137811940748906875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19175697210768892441872061350304137811940748906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (134229880475382247093104429452128964683585242348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19175697210768892441872061350304137811940748906875 + (3966477528095704297679883680907802420970326196 : Int) * 7) * (134229880475382247093104429452128964683585242348125 : Int) = (19203462553465562371955820536070492428887541190247 : Int) * 7 * 19175697210768892441872061350304137811940748906875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082F03LogY ^ 2) * q11EdgeS000G011082F03LogH4)) = N3.frac (19203462553465562371955820536070492428887541190247) (134229880475382247093104429452128964683585242348125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134229880475382247093104429452128964683585242348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (134229880475382247093104429452128964683585242348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19203462553465562371955820536070492428887541190247 : Int) * 134229880475382247093104429452128964683585242348125 = (19203462553465562371955820536070492428887541190247 : Int) * 134229880475382247093104429452128964683585242348125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082F03LogY ^ 2) * q11EdgeS000G011082F03LogH4)) = q11EdgeS000G011082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F03LogY ^ 2) 3 2 q11EdgeS000G011082F03LogH4 q11EdgeS000G011082F03LogH3 q11EdgeS000G011082F03LogH4_exact hBridge32
theorem q11EdgeS000G011082F03LogH2_exact : hsum (q11EdgeS000G011082F03LogY ^ 2) 2 4 = q11EdgeS000G011082F03LogH2 := by
  have hBridge1 : q11EdgeS000G011082F03LogY = N3.frac (49540204419) (1149051832195) := rfl
  have hInt2 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49540204419 : Int) * (49540204419 : Int) * (1320320113070686438518025 : Int) = (2454231853876307127561 : Int) * 1149051832195 * 1149051832195 := rfl
  have hBridge6 : (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) = N3.frac (2454231853876307127561) (1320320113070686438518025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F03LogY ^ 2) = (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) := pow_two q11EdgeS000G011082F03LogY
  have hBridge8 : (q11EdgeS000G011082F03LogY ^ 2) = N3.frac (2454231853876307127561) (1320320113070686438518025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F03LogH2 = N3.frac (35492411942847718908554567518765025383328527193206188983475807898825588192) (177226410966721414393666513383742737772002986519258330119294957396137453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F03LogH3 = N3.frac (19203462553465562371955820536070492428887541190247) (134229880475382247093104429452128964683585242348125) := rfl
  have hInt19 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (134229880475382247093104429452128964683585242348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (177226410966721414393666513383742737772002986519258330119294957396137453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2454231853876307127561 : Int) * (19203462553465562371955820536070492428887541190247 : Int) * (177226410966721414393666513383742737772002986519258330119294957396137453125 : Int) = (47129749503436029821264842016477828927929889354522959616816419598097567 : Int) * 1320320113070686438518025 * 134229880475382247093104429452128964683585242348125 := rfl
  have hBridge23 : ((q11EdgeS000G011082F03LogY ^ 2) * q11EdgeS000G011082F03LogH3) = N3.frac (47129749503436029821264842016477828927929889354522959616816419598097567) (177226410966721414393666513383742737772002986519258330119294957396137453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177226410966721414393666513383742737772002986519258330119294957396137453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (177226410966721414393666513383742737772002986519258330119294957396137453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 177226410966721414393666513383742737772002986519258330119294957396137453125 + (47129749503436029821264842016477828927929889354522959616816419598097567 : Int) * 5) * (177226410966721414393666513383742737772002986519258330119294957396137453125 : Int) = (35492411942847718908554567518765025383328527193206188983475807898825588192 : Int) * 5 * 177226410966721414393666513383742737772002986519258330119294957396137453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082F03LogY ^ 2) * q11EdgeS000G011082F03LogH3)) = N3.frac (35492411942847718908554567518765025383328527193206188983475807898825588192) (177226410966721414393666513383742737772002986519258330119294957396137453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (177226410966721414393666513383742737772002986519258330119294957396137453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (177226410966721414393666513383742737772002986519258330119294957396137453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35492411942847718908554567518765025383328527193206188983475807898825588192 : Int) * 177226410966721414393666513383742737772002986519258330119294957396137453125 = (35492411942847718908554567518765025383328527193206188983475807898825588192 : Int) * 177226410966721414393666513383742737772002986519258330119294957396137453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082F03LogY ^ 2) * q11EdgeS000G011082F03LogH3)) = q11EdgeS000G011082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F03LogY ^ 2) 2 3 q11EdgeS000G011082F03LogH3 q11EdgeS000G011082F03LogH2 q11EdgeS000G011082F03LogH3_exact hBridge32
theorem q11EdgeS000G011082F03LogH1_exact : hsum (q11EdgeS000G011082F03LogY ^ 2) 1 5 = q11EdgeS000G011082F03LogH1 := by
  have hBridge1 : q11EdgeS000G011082F03LogY = N3.frac (49540204419) (1149051832195) := rfl
  have hInt2 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49540204419 : Int) * (49540204419 : Int) * (1320320113070686438518025 : Int) = (2454231853876307127561 : Int) * 1149051832195 * 1149051832195 := rfl
  have hBridge6 : (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) = N3.frac (2454231853876307127561) (1320320113070686438518025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F03LogY ^ 2) = (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) := pow_two q11EdgeS000G011082F03LogY
  have hBridge8 : (q11EdgeS000G011082F03LogY ^ 2) = N3.frac (2454231853876307127561) (1320320113070686438518025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F03LogH1 = N3.frac (234256914790576671116835823186930466879148290285411665642454612113825232445912147247541896303157261) (701986784900080682683004946893955900540946644703586742228147175437594779829824054849796968715234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F03LogH2 = N3.frac (35492411942847718908554567518765025383328527193206188983475807898825588192) (177226410966721414393666513383742737772002986519258330119294957396137453125) := rfl
  have hInt19 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (177226410966721414393666513383742737772002986519258330119294957396137453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233995594966693560894334982297985300180315548234528914076049058479198259943274684949932322905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2454231853876307127561 : Int) * (35492411942847718908554567518765025383328527193206188983475807898825588192 : Int) * (233995594966693560894334982297985300180315548234528914076049058479198259943274684949932322905078125 : Int) = (87106607961036740833613629648388899610914016960917188801851211542324167545820765869857799359712 : Int) * 1320320113070686438518025 * 177226410966721414393666513383742737772002986519258330119294957396137453125 := rfl
  have hBridge23 : ((q11EdgeS000G011082F03LogY ^ 2) * q11EdgeS000G011082F03LogH2) = N3.frac (87106607961036740833613629648388899610914016960917188801851211542324167545820765869857799359712) (233995594966693560894334982297985300180315548234528914076049058479198259943274684949932322905078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233995594966693560894334982297985300180315548234528914076049058479198259943274684949932322905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (701986784900080682683004946893955900540946644703586742228147175437594779829824054849796968715234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 233995594966693560894334982297985300180315548234528914076049058479198259943274684949932322905078125 + (87106607961036740833613629648388899610914016960917188801851211542324167545820765869857799359712 : Int) * 3) * (701986784900080682683004946893955900540946644703586742228147175437594779829824054849796968715234375 : Int) = (234256914790576671116835823186930466879148290285411665642454612113825232445912147247541896303157261 : Int) * 3 * 233995594966693560894334982297985300180315548234528914076049058479198259943274684949932322905078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082F03LogY ^ 2) * q11EdgeS000G011082F03LogH2)) = N3.frac (234256914790576671116835823186930466879148290285411665642454612113825232445912147247541896303157261) (701986784900080682683004946893955900540946644703586742228147175437594779829824054849796968715234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (701986784900080682683004946893955900540946644703586742228147175437594779829824054849796968715234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (701986784900080682683004946893955900540946644703586742228147175437594779829824054849796968715234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234256914790576671116835823186930466879148290285411665642454612113825232445912147247541896303157261 : Int) * 701986784900080682683004946893955900540946644703586742228147175437594779829824054849796968715234375 = (234256914790576671116835823186930466879148290285411665642454612113825232445912147247541896303157261 : Int) * 701986784900080682683004946893955900540946644703586742228147175437594779829824054849796968715234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082F03LogY ^ 2) * q11EdgeS000G011082F03LogH2)) = q11EdgeS000G011082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F03LogY ^ 2) 1 4 q11EdgeS000G011082F03LogH2 q11EdgeS000G011082F03LogH1 q11EdgeS000G011082F03LogH2_exact hBridge32
theorem q11EdgeS000G011082F03LogH0_exact : hsum (q11EdgeS000G011082F03LogY ^ 2) 0 6 = q11EdgeS000G011082F03LogH0 := by
  have hBridge1 : q11EdgeS000G011082F03LogY = N3.frac (49540204419) (1149051832195) := rfl
  have hInt2 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49540204419 : Int) * (49540204419 : Int) * (1320320113070686438518025 : Int) = (2454231853876307127561 : Int) * 1149051832195 * 1149051832195 := rfl
  have hBridge6 : (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) = N3.frac (2454231853876307127561) (1320320113070686438518025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F03LogY ^ 2) = (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) := pow_two q11EdgeS000G011082F03LogY
  have hBridge8 : (q11EdgeS000G011082F03LogY ^ 2) = N3.frac (2454231853876307127561) (1320320113070686438518025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F03LogH0 = N3.frac (309140730665223995825017634674098341539190370056263415567088273274947147656414231004753953398819792060903220439952569159932) (308949090404467388793482609427307017366138659671691265281280382903034464489101341233008892062183031192242601340871845703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F03LogH1 = N3.frac (234256914790576671116835823186930466879148290285411665642454612113825232445912147247541896303157261) (701986784900080682683004946893955900540946644703586742228147175437594779829824054849796968715234375) := rfl
  have hInt19 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (701986784900080682683004946893955900540946644703586742228147175437594779829824054849796968715234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (308949090404467388793482609427307017366138659671691265281280382903034464489101341233008892062183031192242601340871845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2454231853876307127561 : Int) * (234256914790576671116835823186930466879148290285411665642454612113825232445912147247541896303157261 : Int) * (308949090404467388793482609427307017366138659671691265281280382903034464489101341233008892062183031192242601340871845703125 : Int) = (191640260756607031535025246791324173051710384572150285807890371912683167312889771745061336636760868660619099080723456807 : Int) * 1320320113070686438518025 * 701986784900080682683004946893955900540946644703586742228147175437594779829824054849796968715234375 := rfl
  have hBridge23 : ((q11EdgeS000G011082F03LogY ^ 2) * q11EdgeS000G011082F03LogH1) = N3.frac (191640260756607031535025246791324173051710384572150285807890371912683167312889771745061336636760868660619099080723456807) (308949090404467388793482609427307017366138659671691265281280382903034464489101341233008892062183031192242601340871845703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (308949090404467388793482609427307017366138659671691265281280382903034464489101341233008892062183031192242601340871845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (308949090404467388793482609427307017366138659671691265281280382903034464489101341233008892062183031192242601340871845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 308949090404467388793482609427307017366138659671691265281280382903034464489101341233008892062183031192242601340871845703125 + (191640260756607031535025246791324173051710384572150285807890371912683167312889771745061336636760868660619099080723456807 : Int) * 1) * (308949090404467388793482609427307017366138659671691265281280382903034464489101341233008892062183031192242601340871845703125 : Int) = (309140730665223995825017634674098341539190370056263415567088273274947147656414231004753953398819792060903220439952569159932 : Int) * 1 * 308949090404467388793482609427307017366138659671691265281280382903034464489101341233008892062183031192242601340871845703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082F03LogY ^ 2) * q11EdgeS000G011082F03LogH1)) = N3.frac (309140730665223995825017634674098341539190370056263415567088273274947147656414231004753953398819792060903220439952569159932) (308949090404467388793482609427307017366138659671691265281280382903034464489101341233008892062183031192242601340871845703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (308949090404467388793482609427307017366138659671691265281280382903034464489101341233008892062183031192242601340871845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (308949090404467388793482609427307017366138659671691265281280382903034464489101341233008892062183031192242601340871845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (309140730665223995825017634674098341539190370056263415567088273274947147656414231004753953398819792060903220439952569159932 : Int) * 308949090404467388793482609427307017366138659671691265281280382903034464489101341233008892062183031192242601340871845703125 = (309140730665223995825017634674098341539190370056263415567088273274947147656414231004753953398819792060903220439952569159932 : Int) * 308949090404467388793482609427307017366138659671691265281280382903034464489101341233008892062183031192242601340871845703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082F03LogY ^ 2) * q11EdgeS000G011082F03LogH1)) = q11EdgeS000G011082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F03LogY ^ 2) 0 5 q11EdgeS000G011082F03LogH1 q11EdgeS000G011082F03LogH0 q11EdgeS000G011082F03LogH1_exact hBridge32
theorem q11EdgeS000G011082F03LogP0_exact : (q11EdgeS000G011082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G011082F03LogP0 := by
  have hBridge1 : q11EdgeS000G011082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G011082F03LogP1_exact : (q11EdgeS000G011082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G011082F03LogP1 := by
  have hBridge1 : q11EdgeS000G011082F03LogP1 = N3.frac (2454231853876307127561) (1320320113070686438518025) := rfl
  have hBridge2 : q11EdgeS000G011082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082F03LogY = N3.frac (49540204419) (1149051832195) := rfl
  have hInt4 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49540204419 : Int) * (49540204419 : Int) * (1320320113070686438518025 : Int) = (2454231853876307127561 : Int) * 1149051832195 * 1149051832195 := rfl
  have hBridge8 : (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) = N3.frac (2454231853876307127561) (1320320113070686438518025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F03LogY ^ 2) = (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) := pow_two q11EdgeS000G011082F03LogY
  have hBridge10 : (q11EdgeS000G011082F03LogY ^ 2) = N3.frac (2454231853876307127561) (1320320113070686438518025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2454231853876307127561 : Int) * (1320320113070686438518025 : Int) = (2454231853876307127561 : Int) * 1 * 1320320113070686438518025 := rfl
  have hBridge15 : (q11EdgeS000G011082F03LogP0 * (q11EdgeS000G011082F03LogY ^ 2)) = N3.frac (2454231853876307127561) (1320320113070686438518025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2454231853876307127561 : Int) * 1320320113070686438518025 = (2454231853876307127561 : Int) * 1320320113070686438518025 := rfl
  have hBridge19 : (q11EdgeS000G011082F03LogP0 * (q11EdgeS000G011082F03LogY ^ 2)) = q11EdgeS000G011082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F03LogY ^ 2) 0 q11EdgeS000G011082F03LogP0 q11EdgeS000G011082F03LogP1 q11EdgeS000G011082F03LogP0_exact hBridge19
theorem q11EdgeS000G011082F03LogP2_exact : (q11EdgeS000G011082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G011082F03LogP2 := by
  have hBridge1 : q11EdgeS000G011082F03LogP2 = N3.frac (6023253992581135340710194982880210725808721) (1743245200978990221988369213664012528358249900625) := rfl
  have hBridge2 : q11EdgeS000G011082F03LogP1 = N3.frac (2454231853876307127561) (1320320113070686438518025) := rfl
  have hBridge3 : q11EdgeS000G011082F03LogY = N3.frac (49540204419) (1149051832195) := rfl
  have hInt4 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49540204419 : Int) * (49540204419 : Int) * (1320320113070686438518025 : Int) = (2454231853876307127561 : Int) * 1149051832195 * 1149051832195 := rfl
  have hBridge8 : (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) = N3.frac (2454231853876307127561) (1320320113070686438518025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F03LogY ^ 2) = (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) := pow_two q11EdgeS000G011082F03LogY
  have hBridge10 : (q11EdgeS000G011082F03LogY ^ 2) = N3.frac (2454231853876307127561) (1320320113070686438518025) := hBridge9.trans hBridge8
  have hInt11 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1743245200978990221988369213664012528358249900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2454231853876307127561 : Int) * (2454231853876307127561 : Int) * (1743245200978990221988369213664012528358249900625 : Int) = (6023253992581135340710194982880210725808721 : Int) * 1320320113070686438518025 * 1320320113070686438518025 := rfl
  have hBridge15 : (q11EdgeS000G011082F03LogP1 * (q11EdgeS000G011082F03LogY ^ 2)) = N3.frac (6023253992581135340710194982880210725808721) (1743245200978990221988369213664012528358249900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1743245200978990221988369213664012528358249900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1743245200978990221988369213664012528358249900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6023253992581135340710194982880210725808721 : Int) * 1743245200978990221988369213664012528358249900625 = (6023253992581135340710194982880210725808721 : Int) * 1743245200978990221988369213664012528358249900625 := rfl
  have hBridge19 : (q11EdgeS000G011082F03LogP1 * (q11EdgeS000G011082F03LogY ^ 2)) = q11EdgeS000G011082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F03LogY ^ 2) 1 q11EdgeS000G011082F03LogP1 q11EdgeS000G011082F03LogP2 q11EdgeS000G011082F03LogP1_exact hBridge19
theorem q11EdgeS000G011082F03LogP3_exact : (q11EdgeS000G011082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G011082F03LogP3 := by
  have hBridge1 : q11EdgeS000G011082F03LogP3 = N3.frac (14782461812580268444884067683479336877828003295073836268233259481) (2301641700866511875242422251736918672363675149600757534016817628521265625) := rfl
  have hBridge2 : q11EdgeS000G011082F03LogP2 = N3.frac (6023253992581135340710194982880210725808721) (1743245200978990221988369213664012528358249900625) := rfl
  have hBridge3 : q11EdgeS000G011082F03LogY = N3.frac (49540204419) (1149051832195) := rfl
  have hInt4 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49540204419 : Int) * (49540204419 : Int) * (1320320113070686438518025 : Int) = (2454231853876307127561 : Int) * 1149051832195 * 1149051832195 := rfl
  have hBridge8 : (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) = N3.frac (2454231853876307127561) (1320320113070686438518025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F03LogY ^ 2) = (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) := pow_two q11EdgeS000G011082F03LogY
  have hBridge10 : (q11EdgeS000G011082F03LogY ^ 2) = N3.frac (2454231853876307127561) (1320320113070686438518025) := hBridge9.trans hBridge8
  have hInt11 : (1743245200978990221988369213664012528358249900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2301641700866511875242422251736918672363675149600757534016817628521265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6023253992581135340710194982880210725808721 : Int) * (2454231853876307127561 : Int) * (2301641700866511875242422251736918672363675149600757534016817628521265625 : Int) = (14782461812580268444884067683479336877828003295073836268233259481 : Int) * 1743245200978990221988369213664012528358249900625 * 1320320113070686438518025 := rfl
  have hBridge15 : (q11EdgeS000G011082F03LogP2 * (q11EdgeS000G011082F03LogY ^ 2)) = N3.frac (14782461812580268444884067683479336877828003295073836268233259481) (2301641700866511875242422251736918672363675149600757534016817628521265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2301641700866511875242422251736918672363675149600757534016817628521265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2301641700866511875242422251736918672363675149600757534016817628521265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14782461812580268444884067683479336877828003295073836268233259481 : Int) * 2301641700866511875242422251736918672363675149600757534016817628521265625 = (14782461812580268444884067683479336877828003295073836268233259481 : Int) * 2301641700866511875242422251736918672363675149600757534016817628521265625 := rfl
  have hBridge19 : (q11EdgeS000G011082F03LogP2 * (q11EdgeS000G011082F03LogY ^ 2)) = q11EdgeS000G011082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F03LogY ^ 2) 2 q11EdgeS000G011082F03LogP2 q11EdgeS000G011082F03LogP3 q11EdgeS000G011082F03LogP2_exact hBridge19
theorem q11EdgeS000G011082F03LogP4_exact : (q11EdgeS000G011082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G011082F03LogP4 := by
  have hBridge1 : q11EdgeS000G011082F03LogP4 = N3.frac (36279588659144587585987642375685556230246340175865682512518914013904759421119479655841) (3038903830736280011614740029843964937406695431617258624364273486742834544717853051297822375390625) := rfl
  have hBridge2 : q11EdgeS000G011082F03LogP3 = N3.frac (14782461812580268444884067683479336877828003295073836268233259481) (2301641700866511875242422251736918672363675149600757534016817628521265625) := rfl
  have hBridge3 : q11EdgeS000G011082F03LogY = N3.frac (49540204419) (1149051832195) := rfl
  have hInt4 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49540204419 : Int) * (49540204419 : Int) * (1320320113070686438518025 : Int) = (2454231853876307127561 : Int) * 1149051832195 * 1149051832195 := rfl
  have hBridge8 : (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) = N3.frac (2454231853876307127561) (1320320113070686438518025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F03LogY ^ 2) = (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) := pow_two q11EdgeS000G011082F03LogY
  have hBridge10 : (q11EdgeS000G011082F03LogY ^ 2) = N3.frac (2454231853876307127561) (1320320113070686438518025) := hBridge9.trans hBridge8
  have hInt11 : (2301641700866511875242422251736918672363675149600757534016817628521265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3038903830736280011614740029843964937406695431617258624364273486742834544717853051297822375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14782461812580268444884067683479336877828003295073836268233259481 : Int) * (2454231853876307127561 : Int) * (3038903830736280011614740029843964937406695431617258624364273486742834544717853051297822375390625 : Int) = (36279588659144587585987642375685556230246340175865682512518914013904759421119479655841 : Int) * 2301641700866511875242422251736918672363675149600757534016817628521265625 * 1320320113070686438518025 := rfl
  have hBridge15 : (q11EdgeS000G011082F03LogP3 * (q11EdgeS000G011082F03LogY ^ 2)) = N3.frac (36279588659144587585987642375685556230246340175865682512518914013904759421119479655841) (3038903830736280011614740029843964937406695431617258624364273486742834544717853051297822375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3038903830736280011614740029843964937406695431617258624364273486742834544717853051297822375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3038903830736280011614740029843964937406695431617258624364273486742834544717853051297822375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36279588659144587585987642375685556230246340175865682512518914013904759421119479655841 : Int) * 3038903830736280011614740029843964937406695431617258624364273486742834544717853051297822375390625 = (36279588659144587585987642375685556230246340175865682512518914013904759421119479655841 : Int) * 3038903830736280011614740029843964937406695431617258624364273486742834544717853051297822375390625 := rfl
  have hBridge19 : (q11EdgeS000G011082F03LogP3 * (q11EdgeS000G011082F03LogY ^ 2)) = q11EdgeS000G011082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F03LogY ^ 2) 3 q11EdgeS000G011082F03LogP3 q11EdgeS000G011082F03LogP4 q11EdgeS000G011082F03LogP3_exact hBridge19
theorem q11EdgeS000G011082F03LogP5_exact : (q11EdgeS000G011082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G011082F03LogP5 := by
  have hBridge1 : q11EdgeS000G011082F03LogP5 = N3.frac (89038522132802268713068873445636894795772701904566897778754717856993384441821296431898424079566003565733801) (4012325849408667386928345576978013212547255320411574873782862115623824214144173262766349247560818586912241575855478515625) := rfl
  have hBridge2 : q11EdgeS000G011082F03LogP4 = N3.frac (36279588659144587585987642375685556230246340175865682512518914013904759421119479655841) (3038903830736280011614740029843964937406695431617258624364273486742834544717853051297822375390625) := rfl
  have hBridge3 : q11EdgeS000G011082F03LogY = N3.frac (49540204419) (1149051832195) := rfl
  have hInt4 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49540204419 : Int) * (49540204419 : Int) * (1320320113070686438518025 : Int) = (2454231853876307127561 : Int) * 1149051832195 * 1149051832195 := rfl
  have hBridge8 : (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) = N3.frac (2454231853876307127561) (1320320113070686438518025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F03LogY ^ 2) = (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) := pow_two q11EdgeS000G011082F03LogY
  have hBridge10 : (q11EdgeS000G011082F03LogY ^ 2) = N3.frac (2454231853876307127561) (1320320113070686438518025) := hBridge9.trans hBridge8
  have hInt11 : (3038903830736280011614740029843964937406695431617258624364273486742834544717853051297822375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4012325849408667386928345576978013212547255320411574873782862115623824214144173262766349247560818586912241575855478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36279588659144587585987642375685556230246340175865682512518914013904759421119479655841 : Int) * (2454231853876307127561 : Int) * (4012325849408667386928345576978013212547255320411574873782862115623824214144173262766349247560818586912241575855478515625 : Int) = (89038522132802268713068873445636894795772701904566897778754717856993384441821296431898424079566003565733801 : Int) * 3038903830736280011614740029843964937406695431617258624364273486742834544717853051297822375390625 * 1320320113070686438518025 := rfl
  have hBridge15 : (q11EdgeS000G011082F03LogP4 * (q11EdgeS000G011082F03LogY ^ 2)) = N3.frac (89038522132802268713068873445636894795772701904566897778754717856993384441821296431898424079566003565733801) (4012325849408667386928345576978013212547255320411574873782862115623824214144173262766349247560818586912241575855478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4012325849408667386928345576978013212547255320411574873782862115623824214144173262766349247560818586912241575855478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4012325849408667386928345576978013212547255320411574873782862115623824214144173262766349247560818586912241575855478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89038522132802268713068873445636894795772701904566897778754717856993384441821296431898424079566003565733801 : Int) * 4012325849408667386928345576978013212547255320411574873782862115623824214144173262766349247560818586912241575855478515625 = (89038522132802268713068873445636894795772701904566897778754717856993384441821296431898424079566003565733801 : Int) * 4012325849408667386928345576978013212547255320411574873782862115623824214144173262766349247560818586912241575855478515625 := rfl
  have hBridge19 : (q11EdgeS000G011082F03LogP4 * (q11EdgeS000G011082F03LogY ^ 2)) = q11EdgeS000G011082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F03LogY ^ 2) 4 q11EdgeS000G011082F03LogP4 q11EdgeS000G011082F03LogP5 q11EdgeS000G011082F03LogP4_exact hBridge19
theorem q11EdgeS000G011082F03LogP6_exact : (q11EdgeS000G011082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G011082F03LogP6 := by
  have hBridge1 : q11EdgeS000G011082F03LogP6 = N3.frac (218521177240393915598751426064641375670099590728748972829461707378926321004231317332912565232087098826222593633159723801476389361) (5297554519167689731957156157147318036489071938311599423567184105118082834300930469669277296068791580063063641757516289497016787012592851806640625) := rfl
  have hBridge2 : q11EdgeS000G011082F03LogP5 = N3.frac (89038522132802268713068873445636894795772701904566897778754717856993384441821296431898424079566003565733801) (4012325849408667386928345576978013212547255320411574873782862115623824214144173262766349247560818586912241575855478515625) := rfl
  have hBridge3 : q11EdgeS000G011082F03LogY = N3.frac (49540204419) (1149051832195) := rfl
  have hInt4 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49540204419 : Int) * (49540204419 : Int) * (1320320113070686438518025 : Int) = (2454231853876307127561 : Int) * 1149051832195 * 1149051832195 := rfl
  have hBridge8 : (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) = N3.frac (2454231853876307127561) (1320320113070686438518025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F03LogY ^ 2) = (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) := pow_two q11EdgeS000G011082F03LogY
  have hBridge10 : (q11EdgeS000G011082F03LogY ^ 2) = N3.frac (2454231853876307127561) (1320320113070686438518025) := hBridge9.trans hBridge8
  have hInt11 : (4012325849408667386928345576978013212547255320411574873782862115623824214144173262766349247560818586912241575855478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5297554519167689731957156157147318036489071938311599423567184105118082834300930469669277296068791580063063641757516289497016787012592851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89038522132802268713068873445636894795772701904566897778754717856993384441821296431898424079566003565733801 : Int) * (2454231853876307127561 : Int) * (5297554519167689731957156157147318036489071938311599423567184105118082834300930469669277296068791580063063641757516289497016787012592851806640625 : Int) = (218521177240393915598751426064641375670099590728748972829461707378926321004231317332912565232087098826222593633159723801476389361 : Int) * 4012325849408667386928345576978013212547255320411574873782862115623824214144173262766349247560818586912241575855478515625 * 1320320113070686438518025 := rfl
  have hBridge15 : (q11EdgeS000G011082F03LogP5 * (q11EdgeS000G011082F03LogY ^ 2)) = N3.frac (218521177240393915598751426064641375670099590728748972829461707378926321004231317332912565232087098826222593633159723801476389361) (5297554519167689731957156157147318036489071938311599423567184105118082834300930469669277296068791580063063641757516289497016787012592851806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5297554519167689731957156157147318036489071938311599423567184105118082834300930469669277296068791580063063641757516289497016787012592851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5297554519167689731957156157147318036489071938311599423567184105118082834300930469669277296068791580063063641757516289497016787012592851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (218521177240393915598751426064641375670099590728748972829461707378926321004231317332912565232087098826222593633159723801476389361 : Int) * 5297554519167689731957156157147318036489071938311599423567184105118082834300930469669277296068791580063063641757516289497016787012592851806640625 = (218521177240393915598751426064641375670099590728748972829461707378926321004231317332912565232087098826222593633159723801476389361 : Int) * 5297554519167689731957156157147318036489071938311599423567184105118082834300930469669277296068791580063063641757516289497016787012592851806640625 := rfl
  have hBridge19 : (q11EdgeS000G011082F03LogP5 * (q11EdgeS000G011082F03LogY ^ 2)) = q11EdgeS000G011082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F03LogY ^ 2) 5 q11EdgeS000G011082F03LogP5 q11EdgeS000G011082F03LogP6 q11EdgeS000G011082F03LogP5_exact hBridge19
def q11EdgeS000G011082F03LogPositive : QI := ⟨((1952742195485 : Rat) / 549755813888), ((3905484390971 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G011082F03LogPositive_exact : logPos q11EdgeS000G011082F03LogArgument q11EdgeS000G011082F03LogK = q11EdgeS000G011082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G011082F03LogArgument q11EdgeS000G011082F03LogK q11EdgeS000G011082F03LogDown q11EdgeS000G011082F03LogUp q11EdgeS000G011082F03LogY q11EdgeS000G011082F03LogH0 q11EdgeS000G011082F03LogP6 q11EdgeS000G011082F03LogPositive
    q11EdgeS000G011082F03LogDown_exact q11EdgeS000G011082F03LogUp_exact q11EdgeS000G011082F03LogY_exact q11EdgeS000G011082F03LogH0_exact q11EdgeS000G011082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F03LogDown = N3.frac (599296018307) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G011082F03LogUp = N3.frac (1198592036615) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G011082F03LogY = N3.frac (49540204419) (1149051832195) := rfl
  have hBridge7 : q11EdgeS000G011082F03LogH0 = N3.frac (309140730665223995825017634674098341539190370056263415567088273274947147656414231004753953398819792060903220439952569159932) (308949090404467388793482609427307017366138659671691265281280382903034464489101341233008892062183031192242601340871845703125) := rfl
  have hBridge8 : q11EdgeS000G011082F03LogP6 = N3.frac (218521177240393915598751426064641375670099590728748972829461707378926321004231317332912565232087098826222593633159723801476389361) (5297554519167689731957156157147318036489071938311599423567184105118082834300930469669277296068791580063063641757516289497016787012592851806640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (599296018307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599296018306 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G011082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1149051832195 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1149051832194 rfl
  have hInt15 : (0 : Int) * 1149051832195 ≤ (49540204419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49540204419 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G011082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (308949090404467388793482609427307017366138659671691265281280382903034464489101341233008892062183031192242601340871845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (354998518384231946706278602837316707969342310048178405545833016010242904446432560752820767836778403862885196341661758043867119287109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49540204419 : Int) * (309140730665223995825017634674098341539190370056263415567088273274947147656414231004753953398819792060903220439952569159932 : Int) * (354998518384231946706278602837316707969342310048178405545833016010242904446432560752820767836778403862885196341661758043867119287109375 : Int) = (15314894991394218607595376176034694284360370032343546138504699866658616286319737780516198612175932332040218838370669390847266384139508 : Int) * 1149051832195 * 308949090404467388793482609427307017366138659671691265281280382903034464489101341233008892062183031192242601340871845703125 := rfl
  have hBridge21 : (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogH0) = N3.frac (15314894991394218607595376176034694284360370032343546138504699866658616286319737780516198612175932332040218838370669390847266384139508) (354998518384231946706278602837316707969342310048178405545833016010242904446432560752820767836778403862885196341661758043867119287109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (354998518384231946706278602837316707969342310048178405545833016010242904446432560752820767836778403862885196341661758043867119287109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (354998518384231946706278602837316707969342310048178405545833016010242904446432560752820767836778403862885196341661758043867119287109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (15314894991394218607595376176034694284360370032343546138504699866658616286319737780516198612175932332040218838370669390847266384139508 : Int) * (354998518384231946706278602837316707969342310048178405545833016010242904446432560752820767836778403862885196341661758043867119287109375 : Int) = (30629789982788437215190752352069388568720740064687092277009399733317232572639475561032397224351864664080437676741338781694532768279016 : Int) * 1 * 354998518384231946706278602837316707969342310048178405545833016010242904446432560752820767836778403862885196341661758043867119287109375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogH0)) = N3.frac (30629789982788437215190752352069388568720740064687092277009399733317232572639475561032397224351864664080437676741338781694532768279016) (354998518384231946706278602837316707969342310048178405545833016010242904446432560752820767836778403862885196341661758043867119287109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5297554519167689731957156157147318036489071938311599423567184105118082834300930469669277296068791580063063641757516289497016787012592851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6087164726402536132950658725611851134358137975812103332470778758662814557579262748166784952749360435831052311206363202359105174103491896905980526024169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49540204419 : Int) * (218521177240393915598751426064641375670099590728748972829461707378926321004231317332912565232087098826222593633159723801476389361 : Int) * (6087164726402536132950658725611851134358137975812103332470778758662814557579262748166784952749360435831052311206363202359105174103491896905980526024169921875 : Int) = (10825583790369644882845978428410098458622106830790461294107809809284770635289232824634146358251267053863722246183100614002720102945976786259 : Int) * 1149051832195 * 5297554519167689731957156157147318036489071938311599423567184105118082834300930469669277296068791580063063641757516289497016787012592851806640625 := rfl
  have hBridge31 : (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogP6) = N3.frac (10825583790369644882845978428410098458622106830790461294107809809284770635289232824634146358251267053863722246183100614002720102945976786259) (6087164726402536132950658725611851134358137975812103332470778758662814557579262748166784952749360435831052311206363202359105174103491896905980526024169921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1149051832195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (49540204419 : Int) * (49540204419 : Int) * (1320320113070686438518025 : Int) = (2454231853876307127561 : Int) * 1149051832195 * 1149051832195 := rfl
  have hBridge36 : (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) = N3.frac (2454231853876307127561) (1320320113070686438518025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G011082F03LogY ^ 2) = (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogY) := pow_two q11EdgeS000G011082F03LogY
  have hBridge38 : (q11EdgeS000G011082F03LogY ^ 2) = N3.frac (2454231853876307127561) (1320320113070686438518025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1320320113070686438518025 - (2454231853876307127561 : Int) * 1) * (1320320113070686438518025 : Int) = (1317865881216810131390464 : Int) * 1 * 1320320113070686438518025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G011082F03LogY ^ 2)) = N3.frac (1317865881216810131390464) (1320320113070686438518025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6087164726402536132950658725611851134358137975812103332470778758662814557579262748166784952749360435831052311206363202359105174103491896905980526024169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1320320113070686438518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6075849808585685796996367238205240367096272726542982703321609944047285531696761924699703582617776728630349651048895297548101164022990116880593715200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1317865881216810131390464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10825583790369644882845978428410098458622106830790461294107809809284770635289232824634146358251267053863722246183100614002720102945976786259 : Int) * 1320320113070686438518025 * (6075849808585685796996367238205240367096272726542982703321609944047285531696761924699703582617776728630349651048895297548101164022990116880593715200000000000 : Int) = (10825583790369644882845978428410098458622106830790461294107809809284770635289232824634146358251267053863722246183100614002720102945976786259 : Int) * 6087164726402536132950658725611851134358137975812103332470778758662814557579262748166784952749360435831052311206363202359105174103491896905980526024169921875 * (1317865881216810131390464 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogP6) / ((1 : Rat) - (q11EdgeS000G011082F03LogY ^ 2))) = N3.frac (10825583790369644882845978428410098458622106830790461294107809809284770635289232824634146358251267053863722246183100614002720102945976786259) (6075849808585685796996367238205240367096272726542982703321609944047285531696761924699703582617776728630349651048895297548101164022990116880593715200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6075849808585685796996367238205240367096272726542982703321609944047285531696761924699703582617776728630349651048895297548101164022990116880593715200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3037924904292842898498183619102620183548136363271491351660804972023642765848380962349851791308888364315174825524447648774050582011495058440296857600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10825583790369644882845978428410098458622106830790461294107809809284770635289232824634146358251267053863722246183100614002720102945976786259 : Int) * (3037924904292842898498183619102620183548136363271491351660804972023642765848380962349851791308888364315174825524447648774050582011495058440296857600000000000 : Int) = (10825583790369644882845978428410098458622106830790461294107809809284770635289232824634146358251267053863722246183100614002720102945976786259 : Int) * 1 * 6075849808585685796996367238205240367096272726542982703321609944047285531696761924699703582617776728630349651048895297548101164022990116880593715200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogP6) / ((1 : Rat) - (q11EdgeS000G011082F03LogY ^ 2)))) = N3.frac (10825583790369644882845978428410098458622106830790461294107809809284770635289232824634146358251267053863722246183100614002720102945976786259) (3037924904292842898498183619102620183548136363271491351660804972023642765848380962349851791308888364315174825524447648774050582011495058440296857600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G011082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G011082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G011082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G011082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1198592036615 : Int) * 549755813888 - (599296018307 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G011082F03LogUp - q11EdgeS000G011082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198592036614 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (599296018307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1198592036614 : Int) = (1 : Int) * 1099511627776 * (599296018307 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G011082F03LogUp - q11EdgeS000G011082F03LogDown) / q11EdgeS000G011082F03LogDown) = N3.frac (1) (1198592036614) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (354998518384231946706278602837316707969342310048178405545833016010242904446432560752820767836778403862885196341661758043867119287109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3037924904292842898498183619102620183548136363271491351660804972023642765848380962349851791308888364315174825524447648774050582011495058440296857600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (33417173947221271883480019810128822019029499995986404868268854692260070424332190585848369704397772007466923080768924136514556402126445642843265433600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((30629789982788437215190752352069388568720740064687092277009399733317232572639475561032397224351864664080437676741338781694532768279016 : Int) * 3037924904292842898498183619102620183548136363271491351660804972023642765848380962349851791308888364315174825524447648774050582011495058440296857600000000000 - (10825583790369644882845978428410098458622106830790461294107809809284770635289232824634146358251267053863722246183100614002720102945976786259 : Int) * 354998518384231946706278602837316707969342310048178405545833016010242904446432560752820767836778403862885196341661758043867119287109375) * (33417173947221271883480019810128822019029499995986404868268854692260070424332190585848369704397772007466923080768924136514556402126445642843265433600000000000 : Int) = (2883282511939521840764380203452694395514340954017025508507397763021694107677341488704618801033743036341522428625147751362231108481400133983152878047426329967 : Int) * 354998518384231946706278602837316707969342310048178405545833016010242904446432560752820767836778403862885196341661758043867119287109375 * 3037924904292842898498183619102620183548136363271491351660804972023642765848380962349851791308888364315174825524447648774050582011495058440296857600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogP6) / ((1 : Rat) - (q11EdgeS000G011082F03LogY ^ 2))))) = N3.frac (2883282511939521840764380203452694395514340954017025508507397763021694107677341488704618801033743036341522428625147751362231108481400133983152878047426329967) (33417173947221271883480019810128822019029499995986404868268854692260070424332190585848369704397772007466923080768924136514556402126445642843265433600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G011082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (33417173947221271883480019810128822019029499995986404868268854692260070424332190585848369704397772007466923080768924136514556402126445642843265433600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (65267917865666546647421913691657855505916992179660947008337606820820450047523809737985097078901898452083834142126804954129992972903214146178252800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2883282511939521840764380203452694395514340954017025508507397763021694107677341488704618801033743036341522428625147751362231108481400133983152878047426329967 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 33417173947221271883480019810128822019029499995986404868268854692260070424332190585848369704397772007466923080768924136514556402126445642843265433600000000000) * (65267917865666546647421913691657855505916992179660947008337606820820450047523809737985097078901898452083834142126804954129992972903214146178252800000000000000000000 : Int) = (231832777404156129061707682329931341422216262557681533122887845668578256138325264007140313199157985821298441746127041269390040319140768164745293702549865711379029963 : Int) * 33417173947221271883480019810128822019029499995986404868268854692260070424332190585848369704397772007466923080768924136514556402126445642843265433600000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogP6) / ((1 : Rat) - (q11EdgeS000G011082F03LogY ^ 2))))) + ((q11EdgeS000G011082F03LogK : Rat) * L2.lo)) = N3.frac (231832777404156129061707682329931341422216262557681533122887845668578256138325264007140313199157985821298441746127041269390040319140768164745293702549865711379029963) (65267917865666546647421913691657855505916992179660947008337606820820450047523809737985097078901898452083834142126804954129992972903214146178252800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (354998518384231946706278602837316707969342310048178405545833016010242904446432560752820767836778403862885196341661758043867119287109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3037924904292842898498183619102620183548136363271491351660804972023642765848380962349851791308888364315174825524447648774050582011495058440296857600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6683434789444254376696003962025764403805899999197280973653770938452014084866438117169673940879554401493384616153784827302911280425289128568653086720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((30629789982788437215190752352069388568720740064687092277009399733317232572639475561032397224351864664080437676741338781694532768279016 : Int) * 3037924904292842898498183619102620183548136363271491351660804972023642765848380962349851791308888364315174825524447648774050582011495058440296857600000000000 + (10825583790369644882845978428410098458622106830790461294107809809284770635289232824634146358251267053863722246183100614002720102945976786259 : Int) * 354998518384231946706278602837316707969342310048178405545833016010242904446432560752820767836778403862885196341661758043867119287109375) * (6683434789444254376696003962025764403805899999197280973653770938452014084866438117169673940879554401493384616153784827302911280425289128568653086720000000000 : Int) = (576656502387904415785444718316976363625173275807838319638749608082368515609831458593914555479373035658548462030604587272824104901922728408599028571783125533 : Int) * 354998518384231946706278602837316707969342310048178405545833016010242904446432560752820767836778403862885196341661758043867119287109375 * 3037924904292842898498183619102620183548136363271491351660804972023642765848380962349851791308888364315174825524447648774050582011495058440296857600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogP6) / ((1 : Rat) - (q11EdgeS000G011082F03LogY ^ 2))))) = N3.frac (576656502387904415785444718316976363625173275807838319638749608082368515609831458593914555479373035658548462030604587272824104901922728408599028571783125533) (6683434789444254376696003962025764403805899999197280973653770938452014084866438117169673940879554401493384616153784827302911280425289128568653086720000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6683434789444254376696003962025764403805899999197280973653770938452014084866438117169673940879554401493384616153784827302911280425289128568653086720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198592036614 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6683434789444254376696003962025764403805899999197280973653770938452014084866438117169673940879554401493384616153784827302911280425289128568653086720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((576656502387904415785444718316976363625173275807838319638749608082368515609831458593914555479373035658548462030604587272824104901922728408599028571783125533 : Int) * 1198592036614 + (1 : Int) * 6683434789444254376696003962025764403805899999197280973653770938452014084866438117169673940879554401493384616153784827302911280425289128568653086720000000000) * (6683434789444254376696003962025764403805899999197280973653770938452014084866438117169673940879554401493384616153784827302911280425289128568653086720000000000 : Int) = (576656502393480487196969220161755816030387805889201365279109904077587817398507253521872428237509349578945525017905787680558874613803045522044937051783125533 : Int) * 6683434789444254376696003962025764403805899999197280973653770938452014084866438117169673940879554401493384616153784827302911280425289128568653086720000000000 * 1198592036614 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogP6) / ((1 : Rat) - (q11EdgeS000G011082F03LogY ^ 2))))) + ((q11EdgeS000G011082F03LogUp - q11EdgeS000G011082F03LogDown) / q11EdgeS000G011082F03LogDown)) = N3.frac (576656502393480487196969220161755816030387805889201365279109904077587817398507253521872428237509349578945525017905787680558874613803045522044937051783125533) (6683434789444254376696003962025764403805899999197280973653770938452014084866438117169673940879554401493384616153784827302911280425289128568653086720000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G011082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6683434789444254376696003962025764403805899999197280973653770938452014084866438117169673940879554401493384616153784827302911280425289128568653086720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (65267917865666546647421913691657855505916992179660947008337606820820450047523809737985097078901898452083834142126804954129992972903214146178252800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((576656502393480487196969220161755816030387805889201365279109904077587817398507253521872428237509349578945525017905787680558874613803045522044937051783125533 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 6683434789444254376696003962025764403805899999197280973653770938452014084866438117169673940879554401493384616153784827302911280425289128568653086720000000000) * (65267917865666546647421913691657855505916992179660947008337606820820450047523809737985097078901898452083834142126804954129992972903214146178252800000000000000000000 : Int) = (231832777404210583349573994375033277055136180867212051536917727030582508098591941843792742285633502744115721130866045267589059615999087919256318290874321816676327477 : Int) * 6683434789444254376696003962025764403805899999197280973653770938452014084866438117169673940879554401493384616153784827302911280425289128568653086720000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogP6) / ((1 : Rat) - (q11EdgeS000G011082F03LogY ^ 2))))) + ((q11EdgeS000G011082F03LogUp - q11EdgeS000G011082F03LogDown) / q11EdgeS000G011082F03LogDown)) + ((q11EdgeS000G011082F03LogK : Rat) * L2.hi)) = N3.frac (231832777404210583349573994375033277055136180867212051536917727030582508098591941843792742285633502744115721130866045267589059615999087919256318290874321816676327477) (65267917865666546647421913691657855505916992179660947008337606820820450047523809737985097078901898452083834142126804954129992972903214146178252800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (65267917865666546647421913691657855505916992179660947008337606820820450047523809737985097078901898452083834142126804954129992972903214146178252800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905484390970 : Int) * 65267917865666546647421913691657855505916992179660947008337606820820450047523809737985097078901898452083834142126804954129992972903214146178252800000000000000000000 ≤ (231832777404156129061707682329931341422216262557681533122887845668578256138325264007140313199157985821298441746127041269390040319140768164745293702549865711379029963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2082085875685434170837313317732300138037128610833946185076152714641215906908112305148150451959222229857623005418161951447522059675825659107594128565440330007052288 rfl
  have hInt114 : (231832777404156129061707682329931341422216262557681533122887845668578256138325264007140313199157985821298441746127041269390040319140768164745293702549865711379029963 : Int) * 1099511627776 < ((3905484390970 : Int)+1) * 65267917865666546647421913691657855505916992179660947008337606820820450047523809737985097078901898452083834142126804954129992972903214146178252800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63185831989981112476584600373925555367879863568827000823261454106179234140615697432836946626942676222226211136708643002682470913227388487070658671434559669992947711 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogP6) / ((1 : Rat) - (q11EdgeS000G011082F03LogY ^ 2))))) + ((q11EdgeS000G011082F03LogK : Rat) * L2.lo))) = N3.frac (3905484390970) 1099511627776 := root129_rdn_cert (3905484390970 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (65267917865666546647421913691657855505916992179660947008337606820820450047523809737985097078901898452083834142126804954129992972903214146178252800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905484390971 : Int)-1) * 65267917865666546647421913691657855505916992179660947008337606820820450047523809737985097078901898452083834142126804954129992972903214146178252800000000000000000000 < (231832777404210583349573994375033277055136180867212051536917727030582508098591941843792742285633502744115721130866045267589059615999087919256318290874321816676327477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61955208566957076754822088917888492502883644369970718426535143380695039136402651920252429029820634364007681982194041446973638190389189705290610893858286361905201151 rfl
  have hInt118 : (231832777404210583349573994375033277055136180867212051536917727030582508098591941843792742285633502744115721130866045267589059615999087919256318290874321816676327477 : Int) * 1099511627776 ≤ (3905484390971 : Int) * 65267917865666546647421913691657855505916992179660947008337606820820450047523809737985097078901898452083834142126804954129992972903214146178252800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3312709298709469892599824773769363003033347809690228581802463440125410911121157817732668049081264088076152159932763507156354782514024440887641906141713638094798848 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogP6) / ((1 : Rat) - (q11EdgeS000G011082F03LogY ^ 2))))) + ((q11EdgeS000G011082F03LogUp - q11EdgeS000G011082F03LogDown) / q11EdgeS000G011082F03LogDown)) + ((q11EdgeS000G011082F03LogK : Rat) * L2.hi))) = N3.frac (3905484390971) 1099511627776 := root129_rup_cert (3905484390971 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G011082F03LogPositive.lo = N3.frac (1952742195485) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G011082F03LogPositive.hi = N3.frac (3905484390971) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905484390970 : Int) * 549755813888 = (1952742195485 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogP6) / ((1 : Rat) - (q11EdgeS000G011082F03LogY ^ 2))))) + ((q11EdgeS000G011082F03LogK : Rat) * L2.lo))) = q11EdgeS000G011082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905484390971 : Int) * 1099511627776 = (3905484390971 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082F03LogY * q11EdgeS000G011082F03LogP6) / ((1 : Rat) - (q11EdgeS000G011082F03LogY ^ 2))))) + ((q11EdgeS000G011082F03LogUp - q11EdgeS000G011082F03LogDown) / q11EdgeS000G011082F03LogDown)) + ((q11EdgeS000G011082F03LogK : Rat) * L2.hi))) = q11EdgeS000G011082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G011082F03LogValue : QI := ⟨((1952742195485 : Rat) / 549755813888), ((3905484390971 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G011082F03LogValue_exact : logI q11EdgeS000G011082F03LogArgument = q11EdgeS000G011082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G011082F03LogArgument q11EdgeS000G011082F03LogK q11EdgeS000G011082F03LogPositive q11EdgeS000G011082F03LogValue q11EdgeS000G011082F03LogK_exact q11EdgeS000G011082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F03LogArgument = N3.frac (54514137114274929952114539536919774752150361) (1562743144776808804440516743304534025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562743144776808804440516743304534025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562743144776808804440516743304534024999999 rfl
  have hInt7 : (0 : Int) * 1562743144776808804440516743304534025000000 < (54514137114274929952114539536919774752150361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54514137114274929952114539536919774752150360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G011082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082F03LogPositive.lo = N3.frac (1952742195485) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G011082F03LogPositive.hi = N3.frac (3905484390971) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G011082F03LogValue.lo = N3.frac (1952742195485) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G011082F03LogValue.hi = N3.frac (3905484390971) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1952742195485 : Int) * 549755813888 = (1952742195485 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G011082F03LogPositive.lo = q11EdgeS000G011082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3905484390971 : Int) * 1099511627776 = (3905484390971 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G011082F03LogPositive.hi = q11EdgeS000G011082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G011082F03AtanMagnitude : Rat := ((2461108593958629610423 : Rat) / 8416339675000000000)
def q11EdgeS000G011082F03AtanReduced : Rat := ((8416339675000000000 : Rat) / 2461108593958629610423)
def q11EdgeS000G011082F03AtanRatio : Rat := ((8416339675000000000 : Rat) / 2461108593958629610423)
def q11EdgeS000G011082F03AtanDown : Rat := ((3760038609 : Rat) / 1099511627776)
def q11EdgeS000G011082F03AtanUp : Rat := ((1880019305 : Rat) / 549755813888)
def q11EdgeS000G011082F03AtanIndex : Nat := 0
theorem q11EdgeS000G011082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G011082F03AtanArgument = q11EdgeS000G011082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G011082F03AtanArgument = N3.frac (2461108593958629610423) (8416339675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8416339675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8416339674999999999 rfl
  have hInt5 : (0 : Int) * 8416339675000000000 ≤ (2461108593958629610423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2461108593958629610423 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G011082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G011082F03AtanMagnitude = N3.frac (2461108593958629610423) (8416339675000000000) := rfl
  have hInt8 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2461108593958629610423 : Int) * 8416339675000000000 = (2461108593958629610423 : Int) * 8416339675000000000 := rfl
  have hBridge11 : q11EdgeS000G011082F03AtanArgument = q11EdgeS000G011082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G011082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G011082F03AtanMagnitude = q11EdgeS000G011082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G011082F03AtanMagnitude = N3.frac (2461108593958629610423) (8416339675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8416339675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8416339674999999999 rfl
  have hInt5 : (1 : Int) * 8416339675000000000 < (2461108593958629610423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2452692254283629610422 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G011082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2461108593958629610423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2461108593958629610423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8416339675000000000 * (2461108593958629610423 : Int) = (8416339675000000000 : Int) * 1 * (2461108593958629610423 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G011082F03AtanMagnitude) = N3.frac (8416339675000000000) (2461108593958629610423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G011082F03AtanReduced = N3.frac (8416339675000000000) (2461108593958629610423) := rfl
  have hInt14 : (2461108593958629610423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2461108593958629610423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8416339675000000000 : Int) * 2461108593958629610423 = (8416339675000000000 : Int) * 2461108593958629610423 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G011082F03AtanMagnitude) = q11EdgeS000G011082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G011082F03AtanIndex_exact : atIdx q11EdgeS000G011082F03AtanReduced = q11EdgeS000G011082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G011082F03AtanReduced = N3.frac (8416339675000000000) (2461108593958629610423) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2461108593958629610423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2461108593958629610422 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (8416339675000000000 : Int) * 8 < (1 : Int) * 2461108593958629610423 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2393777876558629610422 rfl
  have hBridge13 : q11EdgeS000G011082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G011082F03AtanIndex]
theorem q11EdgeS000G011082F03AtanRatio_exact : (q11EdgeS000G011082F03AtanReduced - (q11EdgeS000G011082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G011082F03AtanReduced * ((q11EdgeS000G011082F03AtanIndex : Rat) / 4)) = q11EdgeS000G011082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G011082F03AtanReduced = N3.frac (8416339675000000000) (2461108593958629610423) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G011082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G011082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G011082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G011082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2461108593958629610423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2461108593958629610423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8416339675000000000 : Int) * 1 - (0 : Int) * 2461108593958629610423) * (2461108593958629610423 : Int) = (8416339675000000000 : Int) * 2461108593958629610423 * 1 := rfl
  have hBridge16 : (q11EdgeS000G011082F03AtanReduced - ((q11EdgeS000G011082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (8416339675000000000) (2461108593958629610423) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2461108593958629610423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8416339675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2461108593958629610423 * 1 := rfl
  have hBridge22 : (q11EdgeS000G011082F03AtanReduced * ((q11EdgeS000G011082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G011082F03AtanReduced * ((q11EdgeS000G011082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2461108593958629610423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2461108593958629610423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8416339675000000000 : Int) * 1 * (2461108593958629610423 : Int) = (8416339675000000000 : Int) * 2461108593958629610423 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082F03AtanReduced - ((q11EdgeS000G011082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082F03AtanReduced * ((q11EdgeS000G011082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8416339675000000000) (2461108593958629610423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G011082F03AtanRatio = N3.frac (8416339675000000000) (2461108593958629610423) := rfl
  have hInt35 : (2461108593958629610423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2461108593958629610423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8416339675000000000 : Int) * 2461108593958629610423 = (8416339675000000000 : Int) * 2461108593958629610423 := rfl
  have hBridge38 : ((q11EdgeS000G011082F03AtanReduced - ((q11EdgeS000G011082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082F03AtanReduced * ((q11EdgeS000G011082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G011082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G011082F03AtanDown_exact : rdn q11EdgeS000G011082F03AtanRatio = q11EdgeS000G011082F03AtanDown := by
  have hBridge1 : q11EdgeS000G011082F03AtanRatio = N3.frac (8416339675000000000) (2461108593958629610423) := rfl
  have hInt2 : 0 < (2461108593958629610423 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (3760038609 : Int) * 2461108593958629610423 ≤ (8416339675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1748829328878891178393 rfl
  have hInt4 : (8416339675000000000 : Int) * 1099511627776 < ((3760038609 : Int)+1) * 2461108593958629610423 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 712279265079738432029 rfl
  have hBridge5 : (rdn q11EdgeS000G011082F03AtanRatio) = N3.frac (3760038609) 1099511627776 := root129_rdn_cert (3760038609 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082F03AtanDown = N3.frac (3760038609) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3760038609 : Int) * 1099511627776 = (3760038609 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G011082F03AtanRatio) = q11EdgeS000G011082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G011082F03AtanUp_exact : rup q11EdgeS000G011082F03AtanRatio = q11EdgeS000G011082F03AtanUp := by
  have hBridge1 : q11EdgeS000G011082F03AtanRatio = N3.frac (8416339675000000000) (2461108593958629610423) := rfl
  have hInt2 : 0 < (2461108593958629610423 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((3760038610 : Int)-1) * 2461108593958629610423 < (8416339675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1748829328878891178392 rfl
  have hInt4 : (8416339675000000000 : Int) * 1099511627776 ≤ (3760038610 : Int) * 2461108593958629610423 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 712279265079738432030 rfl
  have hBridge5 : (rup q11EdgeS000G011082F03AtanRatio) = N3.frac (3760038610) 1099511627776 := root129_rup_cert (3760038610 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082F03AtanUp = N3.frac (1880019305) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3760038610 : Int) * 549755813888 = (1880019305 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G011082F03AtanRatio) = q11EdgeS000G011082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G011082F03AtanH0 : Rat := ((994162327635673909748356145993851002865623747991713256769631162707775373143201302504396283385316153964630143231916478195837 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G011082F03AtanH1 : Rat := ((822349238615548659584083052441552583417241310586615946143745672259782915307202961494189652160124649 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G011082F03AtanH2 : Rat := ((136046087558028806320999147185016782510602610314475644397988877442581257277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G011082F03AtanH3 : Rat := ((16076371783386707175087772969924408092366566967495 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G011082F03AtanH4 : Rat := ((13298056774747850385874007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G011082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082F03AtanP1 : Rat := ((14137890341170654881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G011082F03AtanP2 : Rat := ((199879943298966496268497931930409124161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G011082F03AtanP3 : Rat := ((2825880719760196590814981329261094099276401698266009679841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G011082F03AtanP4 : Rat := ((39951991733198061555495124550797899265014208490592831219162360104039113953921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G011082F03AtanP5 : Rat := ((564836878035310725900299855803501279238231971401033565070510094256817581738571967588212827738401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G011082F03AtanP6 : Rat := ((7985601842312406738845075326094552819479807296579808924756998431860574519005430595549062974973738689805111321785281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G011082F03AtanH6_exact : hsum (-q11EdgeS000G011082F03AtanDown ^ 2) 6 0 = q11EdgeS000G011082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G011082F03AtanDown = N3.frac (3760038609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3760038609 : Int) * (3760038609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14137890341170654881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F03AtanDown ^ 2) = (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) := pow_two q11EdgeS000G011082F03AtanDown
  have hBridge8 : (q11EdgeS000G011082F03AtanDown ^ 2) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F03AtanDown ^ 2)) = N3.frac (-14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G011082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G011082F03AtanH5_exact : hsum (-q11EdgeS000G011082F03AtanDown ^ 2) 5 1 = q11EdgeS000G011082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G011082F03AtanDown = N3.frac (3760038609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3760038609 : Int) * (3760038609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14137890341170654881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F03AtanDown ^ 2) = (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) := pow_two q11EdgeS000G011082F03AtanDown
  have hBridge8 : (q11EdgeS000G011082F03AtanDown ^ 2) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F03AtanDown ^ 2)) = N3.frac (-14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14137890341170654881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F03AtanDown ^ 2)) * q11EdgeS000G011082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082F03AtanDown ^ 2)) * q11EdgeS000G011082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082F03AtanDown ^ 2)) * q11EdgeS000G011082F03AtanH6)) = q11EdgeS000G011082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F03AtanDown ^ 2) 5 0 q11EdgeS000G011082F03AtanH6 q11EdgeS000G011082F03AtanH5 q11EdgeS000G011082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dda517c1890e80b4 : q11EdgeS000G011082F03AtanH4 = N3.frac (13298056774747850385874007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G011082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F03AtanH4_exact : hsum (-q11EdgeS000G011082F03AtanDown ^ 2) 4 2 = q11EdgeS000G011082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G011082F03AtanDown = N3.frac (3760038609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3760038609 : Int) * (3760038609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14137890341170654881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F03AtanDown ^ 2) = (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) := pow_two q11EdgeS000G011082F03AtanDown
  have hBridge8 : (q11EdgeS000G011082F03AtanDown ^ 2) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F03AtanDown ^ 2)) = N3.frac (-14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F03AtanH4 = N3.frac (13298056774747850385874007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dda517c1890e80b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14137890341170654881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14137890341170654881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F03AtanDown ^ 2)) * q11EdgeS000G011082F03AtanH5) = N3.frac (-14137890341170654881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14137890341170654881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298056774747850385874007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082F03AtanDown ^ 2)) * q11EdgeS000G011082F03AtanH5)) = N3.frac (13298056774747850385874007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298056774747850385874007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298056774747850385874007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082F03AtanDown ^ 2)) * q11EdgeS000G011082F03AtanH5)) = q11EdgeS000G011082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F03AtanDown ^ 2) 4 1 q11EdgeS000G011082F03AtanH5 q11EdgeS000G011082F03AtanH4 q11EdgeS000G011082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_177bb90106b83a0a : q11EdgeS000G011082F03AtanH3 = N3.frac (16076371783386707175087772969924408092366566967495) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G011082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F03AtanH3_exact : hsum (-q11EdgeS000G011082F03AtanDown ^ 2) 3 3 = q11EdgeS000G011082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G011082F03AtanDown = N3.frac (3760038609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3760038609 : Int) * (3760038609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14137890341170654881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F03AtanDown ^ 2) = (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) := pow_two q11EdgeS000G011082F03AtanDown
  have hBridge8 : (q11EdgeS000G011082F03AtanDown ^ 2) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F03AtanDown ^ 2)) = N3.frac (-14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F03AtanH3 = N3.frac (16076371783386707175087772969924408092366566967495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_177bb90106b83a0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F03AtanH4 = N3.frac (13298056774747850385874007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dda517c1890e80b4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14137890341170654881 : Int) * (13298056774747850385874007 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-20889607603560736108598564957874835527286463 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F03AtanDown ^ 2)) * q11EdgeS000G011082F03AtanH4) = N3.frac (-20889607603560736108598564957874835527286463) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-20889607603560736108598564957874835527286463 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076371783386707175087772969924408092366566967495 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082F03AtanDown ^ 2)) * q11EdgeS000G011082F03AtanH4)) = N3.frac (16076371783386707175087772969924408092366566967495) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076371783386707175087772969924408092366566967495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076371783386707175087772969924408092366566967495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082F03AtanDown ^ 2)) * q11EdgeS000G011082F03AtanH4)) = q11EdgeS000G011082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F03AtanDown ^ 2) 3 2 q11EdgeS000G011082F03AtanH4 q11EdgeS000G011082F03AtanH3 q11EdgeS000G011082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2e715ead203c74c2 : q11EdgeS000G011082F03AtanH2 = N3.frac (136046087558028806320999147185016782510602610314475644397988877442581257277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G011082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F03AtanH2_exact : hsum (-q11EdgeS000G011082F03AtanDown ^ 2) 2 4 = q11EdgeS000G011082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G011082F03AtanDown = N3.frac (3760038609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3760038609 : Int) * (3760038609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14137890341170654881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F03AtanDown ^ 2) = (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) := pow_two q11EdgeS000G011082F03AtanDown
  have hBridge8 : (q11EdgeS000G011082F03AtanDown ^ 2) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F03AtanDown ^ 2)) = N3.frac (-14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F03AtanH2 = N3.frac (136046087558028806320999147185016782510602610314475644397988877442581257277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2e715ead203c74c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F03AtanH3 = N3.frac (16076371783386707175087772969924408092366566967495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_177bb90106b83a0a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-14137890341170654881 : Int) * (16076371783386707175087772969924408092366566967495 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-227285981357411382952074437588641622729948989403075474960011390093095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F03AtanDown ^ 2)) * q11EdgeS000G011082F03AtanH3) = N3.frac (-227285981357411382952074437588641622729948989403075474960011390093095) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-227285981357411382952074437588641622729948989403075474960011390093095 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136046087558028806320999147185016782510602610314475644397988877442581257277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082F03AtanDown ^ 2)) * q11EdgeS000G011082F03AtanH3)) = N3.frac (136046087558028806320999147185016782510602610314475644397988877442581257277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136046087558028806320999147185016782510602610314475644397988877442581257277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136046087558028806320999147185016782510602610314475644397988877442581257277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082F03AtanDown ^ 2)) * q11EdgeS000G011082F03AtanH3)) = q11EdgeS000G011082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F03AtanDown ^ 2) 2 3 q11EdgeS000G011082F03AtanH3 q11EdgeS000G011082F03AtanH2 q11EdgeS000G011082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d0124b6d72fb76d7 : q11EdgeS000G011082F03AtanH1 = N3.frac (822349238615548659584083052441552583417241310586615946143745672259782915307202961494189652160124649) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G011082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F03AtanH1_exact : hsum (-q11EdgeS000G011082F03AtanDown ^ 2) 1 5 = q11EdgeS000G011082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G011082F03AtanDown = N3.frac (3760038609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3760038609 : Int) * (3760038609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14137890341170654881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F03AtanDown ^ 2) = (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) := pow_two q11EdgeS000G011082F03AtanDown
  have hBridge8 : (q11EdgeS000G011082F03AtanDown ^ 2) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F03AtanDown ^ 2)) = N3.frac (-14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F03AtanH1 = N3.frac (822349238615548659584083052441552583417241310586615946143745672259782915307202961494189652160124649) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d0124b6d72fb76d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F03AtanH2 = N3.frac (136046087558028806320999147185016782510602610314475644397988877442581257277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2e715ead203c74c2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14137890341170654881 : Int) * (136046087558028806320999147185016782510602610314475644397988877442581257277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1923404667240712666768144574993568266643506898456761955115583923893039447883421550250436819037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F03AtanDown ^ 2)) * q11EdgeS000G011082F03AtanH2) = N3.frac (-1923404667240712666768144574993568266643506898456761955115583923893039447883421550250436819037) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1923404667240712666768144574993568266643506898456761955115583923893039447883421550250436819037 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822349238615548659584083052441552583417241310586615946143745672259782915307202961494189652160124649 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082F03AtanDown ^ 2)) * q11EdgeS000G011082F03AtanH2)) = N3.frac (822349238615548659584083052441552583417241310586615946143745672259782915307202961494189652160124649) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822349238615548659584083052441552583417241310586615946143745672259782915307202961494189652160124649 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822349238615548659584083052441552583417241310586615946143745672259782915307202961494189652160124649 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082F03AtanDown ^ 2)) * q11EdgeS000G011082F03AtanH2)) = q11EdgeS000G011082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F03AtanDown ^ 2) 1 4 q11EdgeS000G011082F03AtanH2 q11EdgeS000G011082F03AtanH1 q11EdgeS000G011082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8368b57e2ff3cc34 : q11EdgeS000G011082F03AtanH0 = N3.frac (994162327635673909748356145993851002865623747991713256769631162707775373143201302504396283385316153964630143231916478195837) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G011082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F03AtanH0_exact : hsum (-q11EdgeS000G011082F03AtanDown ^ 2) 0 6 = q11EdgeS000G011082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G011082F03AtanDown = N3.frac (3760038609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3760038609 : Int) * (3760038609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14137890341170654881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F03AtanDown ^ 2) = (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) := pow_two q11EdgeS000G011082F03AtanDown
  have hBridge8 : (q11EdgeS000G011082F03AtanDown ^ 2) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F03AtanDown ^ 2)) = N3.frac (-14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F03AtanH0 = N3.frac (994162327635673909748356145993851002865623747991713256769631162707775373143201302504396283385316153964630143231916478195837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8368b57e2ff3cc34
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F03AtanH1 = N3.frac (822349238615548659584083052441552583417241310586615946143745672259782915307202961494189652160124649) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d0124b6d72fb76d7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14137890341170654881 : Int) * (822349238615548659584083052441552583417241310586615946143745672259782915307202961494189652160124649 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3875427785897269172735227308568751312982247537795670172689560373961333282557428017177627536911138192577977591306753923 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F03AtanDown ^ 2)) * q11EdgeS000G011082F03AtanH1) = N3.frac (-3875427785897269172735227308568751312982247537795670172689560373961333282557428017177627536911138192577977591306753923) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3875427785897269172735227308568751312982247537795670172689560373961333282557428017177627536911138192577977591306753923 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994162327635673909748356145993851002865623747991713256769631162707775373143201302504396283385316153964630143231916478195837 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082F03AtanDown ^ 2)) * q11EdgeS000G011082F03AtanH1)) = N3.frac (994162327635673909748356145993851002865623747991713256769631162707775373143201302504396283385316153964630143231916478195837) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994162327635673909748356145993851002865623747991713256769631162707775373143201302504396283385316153964630143231916478195837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994162327635673909748356145993851002865623747991713256769631162707775373143201302504396283385316153964630143231916478195837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082F03AtanDown ^ 2)) * q11EdgeS000G011082F03AtanH1)) = q11EdgeS000G011082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F03AtanDown ^ 2) 0 5 q11EdgeS000G011082F03AtanH1 q11EdgeS000G011082F03AtanH0 q11EdgeS000G011082F03AtanH1_exact hBridge33
theorem q11EdgeS000G011082F03AtanP0_exact : (q11EdgeS000G011082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G011082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G011082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c565dcc988e58fb0 : q11EdgeS000G011082F03AtanP1 = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G011082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F03AtanP1_exact : (q11EdgeS000G011082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G011082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G011082F03AtanP1 = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c565dcc988e58fb0
  have hBridge2 : q11EdgeS000G011082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082F03AtanDown = N3.frac (3760038609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3760038609 : Int) * (3760038609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14137890341170654881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F03AtanDown ^ 2) = (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) := pow_two q11EdgeS000G011082F03AtanDown
  have hBridge10 : (q11EdgeS000G011082F03AtanDown ^ 2) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14137890341170654881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14137890341170654881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F03AtanP0 * (q11EdgeS000G011082F03AtanDown ^ 2)) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14137890341170654881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14137890341170654881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F03AtanP0 * (q11EdgeS000G011082F03AtanDown ^ 2)) = q11EdgeS000G011082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F03AtanDown ^ 2) 0 q11EdgeS000G011082F03AtanP0 q11EdgeS000G011082F03AtanP1 q11EdgeS000G011082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4615abd340821a0f : q11EdgeS000G011082F03AtanP2 = N3.frac (199879943298966496268497931930409124161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G011082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F03AtanP2_exact : (q11EdgeS000G011082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G011082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G011082F03AtanP2 = N3.frac (199879943298966496268497931930409124161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4615abd340821a0f
  have hBridge2 : q11EdgeS000G011082F03AtanP1 = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c565dcc988e58fb0
  have hBridge3 : q11EdgeS000G011082F03AtanDown = N3.frac (3760038609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3760038609 : Int) * (3760038609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14137890341170654881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F03AtanDown ^ 2) = (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) := pow_two q11EdgeS000G011082F03AtanDown
  have hBridge10 : (q11EdgeS000G011082F03AtanDown ^ 2) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14137890341170654881 : Int) * (14137890341170654881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (199879943298966496268497931930409124161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F03AtanP1 * (q11EdgeS000G011082F03AtanDown ^ 2)) = N3.frac (199879943298966496268497931930409124161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (199879943298966496268497931930409124161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (199879943298966496268497931930409124161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F03AtanP1 * (q11EdgeS000G011082F03AtanDown ^ 2)) = q11EdgeS000G011082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F03AtanDown ^ 2) 1 q11EdgeS000G011082F03AtanP1 q11EdgeS000G011082F03AtanP2 q11EdgeS000G011082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cfcc64fa0bd442e9 : q11EdgeS000G011082F03AtanP3 = N3.frac (2825880719760196590814981329261094099276401698266009679841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G011082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F03AtanP3_exact : (q11EdgeS000G011082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G011082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G011082F03AtanP3 = N3.frac (2825880719760196590814981329261094099276401698266009679841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cfcc64fa0bd442e9
  have hBridge2 : q11EdgeS000G011082F03AtanP2 = N3.frac (199879943298966496268497931930409124161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4615abd340821a0f
  have hBridge3 : q11EdgeS000G011082F03AtanDown = N3.frac (3760038609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3760038609 : Int) * (3760038609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14137890341170654881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F03AtanDown ^ 2) = (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) := pow_two q11EdgeS000G011082F03AtanDown
  have hBridge10 : (q11EdgeS000G011082F03AtanDown ^ 2) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (199879943298966496268497931930409124161 : Int) * (14137890341170654881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2825880719760196590814981329261094099276401698266009679841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F03AtanP2 * (q11EdgeS000G011082F03AtanDown ^ 2)) = N3.frac (2825880719760196590814981329261094099276401698266009679841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2825880719760196590814981329261094099276401698266009679841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2825880719760196590814981329261094099276401698266009679841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F03AtanP2 * (q11EdgeS000G011082F03AtanDown ^ 2)) = q11EdgeS000G011082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F03AtanDown ^ 2) 2 q11EdgeS000G011082F03AtanP2 q11EdgeS000G011082F03AtanP3 q11EdgeS000G011082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7038e0477ac1d4f6 : q11EdgeS000G011082F03AtanP4 = N3.frac (39951991733198061555495124550797899265014208490592831219162360104039113953921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G011082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F03AtanP4_exact : (q11EdgeS000G011082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G011082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G011082F03AtanP4 = N3.frac (39951991733198061555495124550797899265014208490592831219162360104039113953921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7038e0477ac1d4f6
  have hBridge2 : q11EdgeS000G011082F03AtanP3 = N3.frac (2825880719760196590814981329261094099276401698266009679841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cfcc64fa0bd442e9
  have hBridge3 : q11EdgeS000G011082F03AtanDown = N3.frac (3760038609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3760038609 : Int) * (3760038609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14137890341170654881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F03AtanDown ^ 2) = (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) := pow_two q11EdgeS000G011082F03AtanDown
  have hBridge10 : (q11EdgeS000G011082F03AtanDown ^ 2) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2825880719760196590814981329261094099276401698266009679841 : Int) * (14137890341170654881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (39951991733198061555495124550797899265014208490592831219162360104039113953921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F03AtanP3 * (q11EdgeS000G011082F03AtanDown ^ 2)) = N3.frac (39951991733198061555495124550797899265014208490592831219162360104039113953921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39951991733198061555495124550797899265014208490592831219162360104039113953921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (39951991733198061555495124550797899265014208490592831219162360104039113953921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F03AtanP3 * (q11EdgeS000G011082F03AtanDown ^ 2)) = q11EdgeS000G011082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F03AtanDown ^ 2) 3 q11EdgeS000G011082F03AtanP3 q11EdgeS000G011082F03AtanP4 q11EdgeS000G011082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c60146dc0216fd77 : q11EdgeS000G011082F03AtanP5 = N3.frac (564836878035310725900299855803501279238231971401033565070510094256817581738571967588212827738401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G011082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F03AtanP5_exact : (q11EdgeS000G011082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G011082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G011082F03AtanP5 = N3.frac (564836878035310725900299855803501279238231971401033565070510094256817581738571967588212827738401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c60146dc0216fd77
  have hBridge2 : q11EdgeS000G011082F03AtanP4 = N3.frac (39951991733198061555495124550797899265014208490592831219162360104039113953921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7038e0477ac1d4f6
  have hBridge3 : q11EdgeS000G011082F03AtanDown = N3.frac (3760038609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3760038609 : Int) * (3760038609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14137890341170654881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F03AtanDown ^ 2) = (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) := pow_two q11EdgeS000G011082F03AtanDown
  have hBridge10 : (q11EdgeS000G011082F03AtanDown ^ 2) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39951991733198061555495124550797899265014208490592831219162360104039113953921 : Int) * (14137890341170654881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (564836878035310725900299855803501279238231971401033565070510094256817581738571967588212827738401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F03AtanP4 * (q11EdgeS000G011082F03AtanDown ^ 2)) = N3.frac (564836878035310725900299855803501279238231971401033565070510094256817581738571967588212827738401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (564836878035310725900299855803501279238231971401033565070510094256817581738571967588212827738401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (564836878035310725900299855803501279238231971401033565070510094256817581738571967588212827738401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F03AtanP4 * (q11EdgeS000G011082F03AtanDown ^ 2)) = q11EdgeS000G011082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F03AtanDown ^ 2) 4 q11EdgeS000G011082F03AtanP4 q11EdgeS000G011082F03AtanP5 q11EdgeS000G011082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1ad01cd7a91e4c07 : q11EdgeS000G011082F03AtanP6 = N3.frac (7985601842312406738845075326094552819479807296579808924756998431860574519005430595549062974973738689805111321785281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G011082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F03AtanP6_exact : (q11EdgeS000G011082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G011082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G011082F03AtanP6 = N3.frac (7985601842312406738845075326094552819479807296579808924756998431860574519005430595549062974973738689805111321785281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1ad01cd7a91e4c07
  have hBridge2 : q11EdgeS000G011082F03AtanP5 = N3.frac (564836878035310725900299855803501279238231971401033565070510094256817581738571967588212827738401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c60146dc0216fd77
  have hBridge3 : q11EdgeS000G011082F03AtanDown = N3.frac (3760038609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3760038609 : Int) * (3760038609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14137890341170654881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F03AtanDown ^ 2) = (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanDown) := pow_two q11EdgeS000G011082F03AtanDown
  have hBridge10 : (q11EdgeS000G011082F03AtanDown ^ 2) = N3.frac (14137890341170654881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (564836878035310725900299855803501279238231971401033565070510094256817581738571967588212827738401 : Int) * (14137890341170654881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7985601842312406738845075326094552819479807296579808924756998431860574519005430595549062974973738689805111321785281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F03AtanP5 * (q11EdgeS000G011082F03AtanDown ^ 2)) = N3.frac (7985601842312406738845075326094552819479807296579808924756998431860574519005430595549062974973738689805111321785281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7985601842312406738845075326094552819479807296579808924756998431860574519005430595549062974973738689805111321785281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7985601842312406738845075326094552819479807296579808924756998431860574519005430595549062974973738689805111321785281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F03AtanP5 * (q11EdgeS000G011082F03AtanDown ^ 2)) = q11EdgeS000G011082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F03AtanDown ^ 2) 5 q11EdgeS000G011082F03AtanP5 q11EdgeS000G011082F03AtanP6 q11EdgeS000G011082F03AtanP5_exact hBridge19
def q11EdgeS000G011082F03AtanSeries : QI := ⟨((58747935849003562304204840771875880318072059539588387286852859479737349919355877664786945506235059556009544717547148996765369813827639888026474728061252371439 : Rat) / (5005 * 2 ^ 520)), ((58747935864627913798536381889963894605044117957827003323628674253302522591983748613889207834273187728082536191158432229089558678260110112108013469132528581649 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G011082F03AtanShifted : QI := ⟨((58747935849003562304204840771875880318072059539588387286852859479737349919355877664786945506235059556009544717547148996765369813827639888026474728061252371439 : Rat) / (5005 * 2 ^ 520)), ((58747935864627913798536381889963894605044117957827003323628674253302522591983748613889207834273187728082536191158432229089558678260110112108013469132528581649 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G011082F03AtanPositive : QI := ⟨((513576649347602609134772678125839668850977097323511749254279103472923574124094482979948707223775889301664974571344210673822189055961395742049790121375801678693871883668999923 : Rat) / (95462799072265625 * 2 ^ 520)), ((513576649347900619991023962188043500873561689993318125686084897692257380764865892872644351057132771387927801852864820211928680315740722647496243742590052829128648810262638861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G011082F03AtanValue : QI := ⟨((861674401113 : Rat) / 549755813888), ((430837200557 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_47394809ede8c6e1 : q11EdgeS000G011082F03AtanSeries.lo = N3.frac (58747935849003562304204840771875880318072059539588387286852859479737349919355877664786945506235059556009544717547148996765369813827639888026474728061252371439) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac49977db01cb77b : q11EdgeS000G011082F03AtanSeries.hi = N3.frac (58747935864627913798536381889963894605044117957827003323628674253302522591983748613889207834273187728082536191158432229089558678260110112108013469132528581649) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F03AtanSeries_exact : atser q11EdgeS000G011082F03AtanRatio = q11EdgeS000G011082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G011082F03AtanRatio q11EdgeS000G011082F03AtanDown q11EdgeS000G011082F03AtanUp q11EdgeS000G011082F03AtanH0 q11EdgeS000G011082F03AtanP6 q11EdgeS000G011082F03AtanSeries
    q11EdgeS000G011082F03AtanDown_exact q11EdgeS000G011082F03AtanUp_exact q11EdgeS000G011082F03AtanH0_exact q11EdgeS000G011082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F03AtanDown = N3.frac (3760038609) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G011082F03AtanUp = N3.frac (1880019305) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G011082F03AtanH0 = N3.frac (994162327635673909748356145993851002865623747991713256769631162707775373143201302504396283385316153964630143231916478195837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8368b57e2ff3cc34
  have hBridge7 : q11EdgeS000G011082F03AtanP6 = N3.frac (7985601842312406738845075326094552819479807296579808924756998431860574519005430595549062974973738689805111321785281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1ad01cd7a91e4c07
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (3760038609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3760038609 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G011082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (3760038609 : Int) * (994162327635673909748356145993851002865623747991713256769631162707775373143201302504396283385316153964630143231916478195837 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (3738088735523441586387800583219320447368114931316128057510943790470796387517818583275618417764893962578397758957205999079653783070733 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanH0) = N3.frac (3738088735523441586387800583219320447368114931316128057510943790470796387517818583275618417764893962578397758957205999079653783070733) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3760038609 : Int) * (7985601842312406738845075326094552819479807296579808924756998431860574519005430595549062974973738689805111321785281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (30026171243196179177769263295628783785833882731019995206929090046748215896382023319934340339673658234744293255455679367914129 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanP6) = N3.frac (30026171243196179177769263295628783785833882731019995206929090046748215896382023319934340339673658234744293255455679367914129) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (30026171243196179177769263295628783785833882731019995206929090046748215896382023319934340339673658234744293255455679367914129 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (30026171243196179177769263295628783785833882731019995206929090046748215896382023319934340339673658234744293255455679367914129 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanP6) / (13 : Rat)) = N3.frac (30026171243196179177769263295628783785833882731019995206929090046748215896382023319934340339673658234744293255455679367914129) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((3738088735523441586387800583219320447368114931316128057510943790470796387517818583275618417764893962578397758957205999079653783070733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (30026171243196179177769263295628783785833882731019995206929090046748215896382023319934340339673658234744293255455679367914129 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (58747935849003562304204840771875880318072059539588387286852859479737349919355877664786945506235059556009544717547148996765369813827639888026474728061252371439 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanH0) - ((q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanP6) / (13 : Rat))) = N3.frac (58747935849003562304204840771875880318072059539588387286852859479737349919355877664786945506235059556009544717547148996765369813827639888026474728061252371439) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((3738088735523441586387800583219320447368114931316128057510943790470796387517818583275618417764893962578397758957205999079653783070733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (30026171243196179177769263295628783785833882731019995206929090046748215896382023319934340339673658234744293255455679367914129 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (58747935849003562304204840771899000469929320597555269619590493643252442009058763061096280905571055682249758875503498438826918530668392993833175601174546250769 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanH0) + ((q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanP6) / (13 : Rat))) = N3.frac (58747935849003562304204840771899000469929320597555269619590493643252442009058763061096280905571055682249758875503498438826918530668392993833175601174546250769) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1880019305 : Int) * 1099511627776 - (3760038609 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G011082F03AtanUp - q11EdgeS000G011082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((58747935849003562304204840771899000469929320597555269619590493643252442009058763061096280905571055682249758875503498438826918530668392993833175601174546250769 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (58747935864627913798536381889963894605044117957827003323628674253302522591983748613889207834273187728082536191158432229089558678260110112108013469132528581649 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanH0) + ((q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G011082F03AtanUp - q11EdgeS000G011082F03AtanDown)) = N3.frac (58747935864627913798536381889963894605044117957827003323628674253302522591983748613889207834273187728082536191158432229089558678260110112108013469132528581649) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G011082F03AtanSeries.lo = N3.frac (58747935849003562304204840771875880318072059539588387286852859479737349919355877664786945506235059556009544717547148996765369813827639888026474728061252371439) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47394809ede8c6e1
  have hBridge52 : q11EdgeS000G011082F03AtanSeries.hi = N3.frac (58747935864627913798536381889963894605044117957827003323628674253302522591983748613889207834273187728082536191158432229089558678260110112108013469132528581649) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac49977db01cb77b
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (58747935849003562304204840771875880318072059539588387286852859479737349919355877664786945506235059556009544717547148996765369813827639888026474728061252371439 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (58747935849003562304204840771875880318072059539588387286852859479737349919355877664786945506235059556009544717547148996765369813827639888026474728061252371439 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanH0) - ((q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanP6) / (13 : Rat))) = q11EdgeS000G011082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (58747935864627913798536381889963894605044117957827003323628674253302522591983748613889207834273187728082536191158432229089558678260110112108013469132528581649 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (58747935864627913798536381889963894605044117957827003323628674253302522591983748613889207834273187728082536191158432229089558678260110112108013469132528581649 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanH0) + ((q11EdgeS000G011082F03AtanDown * q11EdgeS000G011082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G011082F03AtanUp - q11EdgeS000G011082F03AtanDown)) = q11EdgeS000G011082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_278f01909a9524a0 : q11EdgeS000G011082F03AtanShifted.lo = N3.frac (58747935849003562304204840771875880318072059539588387286852859479737349919355877664786945506235059556009544717547148996765369813827639888026474728061252371439) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a4606482efdf3dd5 : q11EdgeS000G011082F03AtanShifted.hi = N3.frac (58747935864627913798536381889963894605044117957827003323628674253302522591983748613889207834273187728082536191158432229089558678260110112108013469132528581649) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F03AtanShifted_exact : atanS q11EdgeS000G011082F03AtanReduced = q11EdgeS000G011082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G011082F03AtanReduced q11EdgeS000G011082F03AtanRatio q11EdgeS000G011082F03AtanIndex q11EdgeS000G011082F03AtanSeries q11EdgeS000G011082F03AtanShifted
    q11EdgeS000G011082F03AtanIndex_exact q11EdgeS000G011082F03AtanRatio_exact q11EdgeS000G011082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F03AtanSeries.lo = N3.frac (58747935849003562304204840771875880318072059539588387286852859479737349919355877664786945506235059556009544717547148996765369813827639888026474728061252371439) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47394809ede8c6e1
  have hBridge5 : q11EdgeS000G011082F03AtanSeries.hi = N3.frac (58747935864627913798536381889963894605044117957827003323628674253302522591983748613889207834273187728082536191158432229089558678260110112108013469132528581649) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac49977db01cb77b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (58747935849003562304204840771875880318072059539588387286852859479737349919355877664786945506235059556009544717547148996765369813827639888026474728061252371439 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (58747935849003562304204840771875880318072059539588387286852859479737349919355877664786945506235059556009544717547148996765369813827639888026474728061252371439 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G011082F03AtanSeries.lo) = N3.frac (58747935849003562304204840771875880318072059539588387286852859479737349919355877664786945506235059556009544717547148996765369813827639888026474728061252371439) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (58747935864627913798536381889963894605044117957827003323628674253302522591983748613889207834273187728082536191158432229089558678260110112108013469132528581649 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (58747935864627913798536381889963894605044117957827003323628674253302522591983748613889207834273187728082536191158432229089558678260110112108013469132528581649 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G011082F03AtanSeries.hi) = N3.frac (58747935864627913798536381889963894605044117957827003323628674253302522591983748613889207834273187728082536191158432229089558678260110112108013469132528581649) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G011082F03AtanShifted.lo = N3.frac (58747935849003562304204840771875880318072059539588387286852859479737349919355877664786945506235059556009544717547148996765369813827639888026474728061252371439) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_278f01909a9524a0
  have hBridge17 : q11EdgeS000G011082F03AtanShifted.hi = N3.frac (58747935864627913798536381889963894605044117957827003323628674253302522591983748613889207834273187728082536191158432229089558678260110112108013469132528581649) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4606482efdf3dd5
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (58747935849003562304204840771875880318072059539588387286852859479737349919355877664786945506235059556009544717547148996765369813827639888026474728061252371439 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (58747935849003562304204840771875880318072059539588387286852859479737349919355877664786945506235059556009544717547148996765369813827639888026474728061252371439 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G011082F03AtanSeries.lo) = q11EdgeS000G011082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (58747935864627913798536381889963894605044117957827003323628674253302522591983748613889207834273187728082536191158432229089558678260110112108013469132528581649 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (58747935864627913798536381889963894605044117957827003323628674253302522591983748613889207834273187728082536191158432229089558678260110112108013469132528581649 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G011082F03AtanSeries.hi) = q11EdgeS000G011082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G011082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4eb71141f0bd07ab : q11EdgeS000G011082F03AtanPositive.lo = N3.frac (513576649347602609134772678125839668850977097323511749254279103472923574124094482979948707223775889301664974571344210673822189055961395742049790121375801678693871883668999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed5e1b53f0cf54c1 : q11EdgeS000G011082F03AtanPositive.hi = N3.frac (513576649347900619991023962188043500873561689993318125686084897692257380764865892872644351057132771387927801852864820211928680315740722647496243742590052829128648810262638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F03AtanPositive_exact : atanP q11EdgeS000G011082F03AtanMagnitude = q11EdgeS000G011082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G011082F03AtanMagnitude q11EdgeS000G011082F03AtanReduced q11EdgeS000G011082F03AtanShifted q11EdgeS000G011082F03AtanPositive
    q11EdgeS000G011082F03AtanReduced_exact q11EdgeS000G011082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F03AtanMagnitude = N3.frac (2461108593958629610423) (8416339675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8416339675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8416339674999999999 rfl
  have hInt7 : (1 : Int) * 8416339675000000000 < (2461108593958629610423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2452692254283629610422 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G011082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G011082F03AtanShifted.lo = N3.frac (58747935849003562304204840771875880318072059539588387286852859479737349919355877664786945506235059556009544717547148996765369813827639888026474728061252371439) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_278f01909a9524a0
  have hBridge24 : q11EdgeS000G011082F03AtanShifted.hi = N3.frac (58747935864627913798536381889963894605044117957827003323628674253302522591983748613889207834273187728082536191158432229089558678260110112108013469132528581649) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4606482efdf3dd5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (58747935864627913798536381889963894605044117957827003323628674253302522591983748613889207834273187728082536191158432229089558678260110112108013469132528581649 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (513576649347602609134772678125839668850977097323511749254279103472923574124094482979948707223775889301664974571344210673822189055961395742049790121375801678693871883668999923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082F03AtanShifted.hi) = N3.frac (513576649347602609134772678125839668850977097323511749254279103472923574124094482979948707223775889301664974571344210673822189055961395742049790121375801678693871883668999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (58747935849003562304204840771875880318072059539588387286852859479737349919355877664786945506235059556009544717547148996765369813827639888026474728061252371439 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (513576649347900619991023962188043500873561689993318125686084897692257380764865892872644351057132771387927801852864820211928680315740722647496243742590052829128648810262638861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082F03AtanShifted.lo) = N3.frac (513576649347900619991023962188043500873561689993318125686084897692257380764865892872644351057132771387927801852864820211928680315740722647496243742590052829128648810262638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G011082F03AtanPositive.lo = N3.frac (513576649347602609134772678125839668850977097323511749254279103472923574124094482979948707223775889301664974571344210673822189055961395742049790121375801678693871883668999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4eb71141f0bd07ab
  have hBridge46 : q11EdgeS000G011082F03AtanPositive.hi = N3.frac (513576649347900619991023962188043500873561689993318125686084897692257380764865892872644351057132771387927801852864820211928680315740722647496243742590052829128648810262638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed5e1b53f0cf54c1
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (513576649347602609134772678125839668850977097323511749254279103472923574124094482979948707223775889301664974571344210673822189055961395742049790121375801678693871883668999923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (513576649347602609134772678125839668850977097323511749254279103472923574124094482979948707223775889301664974571344210673822189055961395742049790121375801678693871883668999923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082F03AtanShifted.hi) = q11EdgeS000G011082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (513576649347900619991023962188043500873561689993318125686084897692257380764865892872644351057132771387927801852864820211928680315740722647496243742590052829128648810262638861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (513576649347900619991023962188043500873561689993318125686084897692257380764865892872644351057132771387927801852864820211928680315740722647496243742590052829128648810262638861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082F03AtanShifted.lo) = q11EdgeS000G011082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G011082F03AtanValue_exact : atanI q11EdgeS000G011082F03AtanArgument = q11EdgeS000G011082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G011082F03AtanArgument q11EdgeS000G011082F03AtanMagnitude q11EdgeS000G011082F03AtanPositive q11EdgeS000G011082F03AtanValue
    q11EdgeS000G011082F03AtanMagnitude_exact q11EdgeS000G011082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F03AtanArgument = N3.frac (2461108593958629610423) (8416339675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8416339675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8416339674999999999 rfl
  have hInt7 : (0 : Int) * 8416339675000000000 ≤ (2461108593958629610423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2461108593958629610423 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G011082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082F03AtanPositive.lo = N3.frac (513576649347602609134772678125839668850977097323511749254279103472923574124094482979948707223775889301664974571344210673822189055961395742049790121375801678693871883668999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4eb71141f0bd07ab
  have hBridge10 : q11EdgeS000G011082F03AtanPositive.hi = N3.frac (513576649347900619991023962188043500873561689993318125686084897692257380764865892872644351057132771387927801852864820211928680315740722647496243742590052829128648810262638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed5e1b53f0cf54c1
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1723348802226 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (513576649347602609134772678125839668850977097323511749254279103472923574124094482979948707223775889301664974571344210673822189055961395742049790121375801678693871883668999923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27536852629389379831219458851139242768200957442054626007565216477971064827666641725552032884330649451467159991342466484175841233073956933977107606279714808901416527748661248 rfl
  have hInt13 : (513576649347602609134772678125839668850977097323511749254279103472923574124094482979948707223775889301664974571344210673822189055961395742049790121375801678693871883668999923 : Int) * 1099511627776 < ((1723348802226 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 300129547221014421357100829801303432368684911366856159419712249468451928192441281218263303357492356679336597089826296623846806147169170910661078005416822791098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G011082F03AtanPositive.lo) = N3.frac (1723348802226) 1099511627776 := root129_rdn_cert (1723348802226 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1723348802228 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (513576649347900619991023962188043500873561689993318125686084897692257380764865892872644351057132771387927801852864820211928680315740722647496243742590052829128648810262638861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27536854430754463166800155255556448668041725912135301788492660432559451247855562540298605641443716185329800645353409248037798213893890157109930058005405887319828135344603135 rfl
  have hInt17 : (513576649347900619991023962188043500873561689993318125686084897692257380764865892872644351057132771387927801852864820211928680315740722647496243742590052829128648810262638861 : Int) * 1099511627776 ≤ (1723348802228 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 300129545419649338021520133396886226468844142896775483638784805513863541772252360403516730600379289945473956435815353859984849166349237687528255553691131712680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G011082F03AtanPositive.hi) = N3.frac (1723348802228) 1099511627776 := root129_rup_cert (1723348802228 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G011082F03AtanValue.lo = N3.frac (861674401113) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G011082F03AtanValue.hi = N3.frac (430837200557) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1723348802226 : Int) * 549755813888 = (861674401113 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G011082F03AtanPositive.lo) = q11EdgeS000G011082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1723348802228 : Int) * 274877906944 = (430837200557 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G011082F03AtanPositive.hi) = q11EdgeS000G011082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G011082F03 : EV := ⟨⟨((2537079452899 : Rat) / 549755813888), ((2537079452901 : Rat) / 549755813888)⟩, ⟨((1952742195485 : Rat) / 1099511627776), ((3905484390971 : Rat) / 2199023255552)⟩, ⟨((861674401113 : Rat) / 549755813888), ((430837200557 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G011082F03AtU_exact : edge q11EdgeS000G011082F03U q11EdgeS000G011082Y = q11EdgeS000G011082F03 := by
  refine q11Edge082_exact q11EdgeS000G011082F03U q11EdgeS000G011082Y q11EdgeS000G011082F03LogArgument q11EdgeS000G011082F03AtanArgument q11EdgeS000G011082F03LogValue q11EdgeS000G011082F03AtanValue q11EdgeS000G011082F03
    q11EdgeS000G011082F03LogArgument_exact q11EdgeS000G011082F03AtanArgument_exact q11EdgeS000G011082F03LogValue_exact q11EdgeS000G011082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F03U = N3.frac (7383325781875888831269) (1250097254127377405000) := rfl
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
  have hInt18 : (0 : Int) * 1250097254127377405000 ≤ (7383325781875888831269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7383325781875888831269 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G011082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250019450825475481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250019450825475480 rfl
  have hInt22 : (0 : Int) * 250019450825475481 ≤ (5049803805000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5049803805000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G011082F03LogValue.lo = N3.frac (1952742195485) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G011082F03LogValue.hi = N3.frac (3905484390971) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1952742195485 : Int) * (1099511627776 : Int) = (1952742195485 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F03LogValue.lo) = N3.frac (1952742195485) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3905484390971 : Int) * (2199023255552 : Int) = (3905484390971 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F03LogValue.hi) = N3.frac (3905484390971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G011082F03AtanValue.lo = N3.frac (861674401113) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G011082F03AtanValue.hi = N3.frac (430837200557) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1952742195485 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (853230567709 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F03LogValue.lo) - (1 : Rat)) = N3.frac (853230567709) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374496466763900665017432801280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7383325781875888831269 : Int) * (853230567709 : Int) * (1374496466763900665017432801280000 : Int) = (6299679248450460930482621380892721 : Int) * 1250097254127377405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F03LogValue.lo) - (1 : Rat))) = N3.frac (6299679248450460930482621380892721) (1374496466763900665017432801280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147650729318594789089738752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5049803805000000 : Int) * (861674401113 : Int) * (2147650729318594789089738752 : Int) = (67988854209555056796328125 : Int) * 250019450825475481 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G011082Y * q11EdgeS000G011082F03AtanValue.lo) = N3.frac (67988854209555056796328125) (2147650729318594789089738752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374496466763900665017432801280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147650729318594789089738752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374496466763900665017432801280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6299679248450460930482621380892721 : Int) * 2147650729318594789089738752 + (67988854209555056796328125 : Int) * 1374496466763900665017432801280000) * (1374496466763900665017432801280000 : Int) = (6343192115144576166832271380892721 : Int) * 1374496466763900665017432801280000 * 2147650729318594789089738752 := rfl
  have hBridge57 : ((q11EdgeS000G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F03AtanValue.lo)) = N3.frac (6343192115144576166832271380892721) (1374496466763900665017432801280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3905484390971 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706461135419 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F03LogValue.hi) - (1 : Rat)) = N3.frac (1706461135419) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7383325781875888831269 : Int) * (1706461135419 : Int) * (2748992933527801330034865602560000 : Int) = (12599358496908305186747118650616711 : Int) * 1250097254127377405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F03LogValue.hi) - (1 : Rat))) = N3.frac (12599358496908305186747118650616711) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073825364659297394544869376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5049803805000000 : Int) * (430837200557 : Int) * (1073825364659297394544869376 : Int) = (33994427104816979990390625 : Int) * 250019450825475481 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G011082Y * q11EdgeS000G011082F03AtanValue.hi) = N3.frac (33994427104816979990390625) (1073825364659297394544869376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073825364659297394544869376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12599358496908305186747118650616711 : Int) * 1073825364659297394544869376 + (33994427104816979990390625 : Int) * 2748992933527801330034865602560000) * (2748992933527801330034865602560000 : Int) = (12686384230296636655522518650616711 : Int) * 2748992933527801330034865602560000 * 1073825364659297394544869376 := rfl
  have hBridge77 : ((q11EdgeS000G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F03AtanValue.hi)) = N3.frac (12686384230296636655522518650616711) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374496466763900665017432801280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5074158905798 : Int) * 1374496466763900665017432801280000 ≤ (6343192115144576166832271380892721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 570090360143888034816196918378496 rfl
  have hInt80 : (6343192115144576166832271380892721 : Int) * 1099511627776 < ((5074158905798 : Int)+1) * 1374496466763900665017432801280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804406106620012630201235882901503 rfl
  have hBridge81 : (rdn ((q11EdgeS000G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F03AtanValue.lo))) = N3.frac (5074158905798) 1099511627776 := root129_rdn_cert (5074158905798 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748992933527801330034865602560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5074158905802 : Int)-1) * 2748992933527801330034865602560000 < (12686384230296636655522518650616711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1122300828566938296956793426804735 rfl
  have hInt84 : (12686384230296636655522518650616711 : Int) * 1099511627776 ≤ (5074158905802 : Int) * 2748992933527801330034865602560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1626692104960863033078072175755264 rfl
  have hBridge85 : (rup ((q11EdgeS000G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F03AtanValue.hi))) = N3.frac (5074158905802) 1099511627776 := root129_rup_cert (5074158905802 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G011082F03.g.lo = N3.frac (2537079452899) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5074158905798 : Int) * 549755813888 = (2537079452899 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F03AtanValue.lo))) = q11EdgeS000G011082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G011082F03.g.hi = N3.frac (2537079452901) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5074158905802 : Int) * 549755813888 = (2537079452901 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F03AtanValue.hi))) = q11EdgeS000G011082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G011082F03.l.lo = N3.frac (1952742195485) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1952742195485 : Int) * 1099511627776 = (1952742195485 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F03LogValue.lo) = q11EdgeS000G011082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G011082F03.l.hi = N3.frac (3905484390971) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3905484390971 : Int) * 2199023255552 = (3905484390971 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F03LogValue.hi) = q11EdgeS000G011082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G011082F03.a.lo = N3.frac (861674401113) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (861674401113 : Int) * 549755813888 = (861674401113 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G011082F03AtanValue.lo = q11EdgeS000G011082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G011082F03.a.hi = N3.frac (430837200557) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (430837200557 : Int) * 274877906944 = (430837200557 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G011082F03AtanValue.hi = q11EdgeS000G011082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G011082F03_exact : edge (q11EdgeS000G011082X + frequencyEdge 3) q11EdgeS000G011082Y = q11EdgeS000G011082F03 := by
  rw [q11EdgeS000G011082F03U_exact]
  exact q11EdgeS000G011082F03AtU_exact

end Li2Lean.P0.Q11Data
end
