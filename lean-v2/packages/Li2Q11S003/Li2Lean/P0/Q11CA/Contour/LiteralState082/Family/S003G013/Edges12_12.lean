/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G013.Coordinates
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
def q11EdgeS003G013082F03U : Rat := ((7438915910869306312989 : Rat) / 1266692313233418805000)
def q11EdgeS003G013082F03LogArgument : Rat := ((55446890128768735669595941975782529230114121 : Rat) / 1604509416404629581060776268527628025000000)
def q11EdgeS003G013082F03AtanArgument : Rat := ((7438915910869306312989 : Rat) / 330787242475000000000)
theorem q11EdgeS003G013082F03U_exact : q11EdgeS003G013082X + frequencyEdge 3 = q11EdgeS003G013082F03U := by
  have hBridge1 : q11EdgeS003G013082X = N3.frac (3005492814552340495489) (1266692313233418805000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3005492814552340495489 : Int) * 2 + (7 : Int) * 1266692313233418805000) * (1266692313233418805000 : Int) = (7438915910869306312989 : Int) * 1266692313233418805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G013082X + frequencyEdge 3) = N3.frac (7438915910869306312989) (1266692313233418805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G013082F03U = N3.frac (7438915910869306312989) (1266692313233418805000) := rfl
  have hInt9 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7438915910869306312989 : Int) * 1266692313233418805000 = (7438915910869306312989 : Int) * 1266692313233418805000 := rfl
  have hBridge12 : (q11EdgeS003G013082X + frequencyEdge 3) = q11EdgeS003G013082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G013082F03LogArgument_exact : q11EdgeS003G013082F03U ^ 2 + q11EdgeS003G013082Y ^ 2 = q11EdgeS003G013082F03LogArgument := by
  have hBridge1 : q11EdgeS003G013082F03U = N3.frac (7438915910869306312989) (1266692313233418805000) := rfl
  have hInt2 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7438915910869306312989 : Int) * (7438915910869306312989 : Int) * (1604509416404629581060776268527628025000000 : Int) = (55337469928984521225470316975782529230114121 : Int) * 1266692313233418805000 * 1266692313233418805000 := rfl
  have hBridge6 : (q11EdgeS003G013082F03U * q11EdgeS003G013082F03U) = N3.frac (55337469928984521225470316975782529230114121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F03U ^ 2) = (q11EdgeS003G013082F03U * q11EdgeS003G013082F03U) := pow_two q11EdgeS003G013082F03U
  have hBridge8 : (q11EdgeS003G013082F03U ^ 2) = N3.frac (55337469928984521225470316975782529230114121) (1604509416404629581060776268527628025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt10 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (66157448495000000 : Int) * (66157448495000000 : Int) * (64180376656185183242431050741105121 : Int) = (4376807991368577765025000000000000 : Int) * 253338462646683761 * 253338462646683761 := rfl
  have hBridge14 : (q11EdgeS003G013082Y * q11EdgeS003G013082Y) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G013082Y ^ 2) = (q11EdgeS003G013082Y * q11EdgeS003G013082Y) := pow_two q11EdgeS003G013082Y
  have hBridge16 : (q11EdgeS003G013082Y ^ 2) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := hBridge15.trans hBridge14
  have hInt17 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((55337469928984521225470316975782529230114121 : Int) * 64180376656185183242431050741105121 + (4376807991368577765025000000000000 : Int) * 1604509416404629581060776268527628025000000) * (1604509416404629581060776268527628025000000 : Int) = (55446890128768735669595941975782529230114121 : Int) * 1604509416404629581060776268527628025000000 * 64180376656185183242431050741105121 := rfl
  have hBridge21 : ((q11EdgeS003G013082F03U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = N3.frac (55446890128768735669595941975782529230114121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G013082F03LogArgument = N3.frac (55446890128768735669595941975782529230114121) (1604509416404629581060776268527628025000000) := rfl
  have hInt23 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55446890128768735669595941975782529230114121 : Int) * 1604509416404629581060776268527628025000000 = (55446890128768735669595941975782529230114121 : Int) * 1604509416404629581060776268527628025000000 := rfl
  have hBridge26 : ((q11EdgeS003G013082F03U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = q11EdgeS003G013082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G013082F03AtanArgument_exact : q11EdgeS003G013082F03U / q11EdgeS003G013082Y = q11EdgeS003G013082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G013082F03U = N3.frac (7438915910869306312989) (1266692313233418805000) := rfl
  have hBridge2 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (66157448495000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7438915910869306312989 : Int) * 253338462646683761 * (330787242475000000000 : Int) = (7438915910869306312989 : Int) * 1266692313233418805000 * (66157448495000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G013082F03U / q11EdgeS003G013082Y) = N3.frac (7438915910869306312989) (330787242475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G013082F03AtanArgument = N3.frac (7438915910869306312989) (330787242475000000000) := rfl
  have hInt10 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7438915910869306312989 : Int) * 330787242475000000000 = (7438915910869306312989 : Int) * 330787242475000000000 := rfl
  have hBridge13 : (q11EdgeS003G013082F03U / q11EdgeS003G013082Y) = q11EdgeS003G013082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G013082F03LogK : Int := 5
def q11EdgeS003G013082F03LogDown : Rat := ((1187366442767 : Rat) / 1099511627776)
def q11EdgeS003G013082F03LogUp : Rat := ((74210402673 : Rat) / 68719476736)
def q11EdgeS003G013082F03LogY : Rat := ((87854814991 : Rat) / 2286878070543)
theorem q11EdgeS003G013082F03LogK_exact : logRed q11EdgeS003G013082F03LogArgument = q11EdgeS003G013082F03LogK := by
  have hBridge1 : q11EdgeS003G013082F03LogArgument = N3.frac (55446890128768735669595941975782529230114121) (1604509416404629581060776268527628025000000) := rfl
  have hInt2 : (1604509416404629581060776268527628025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (670027618200338258605118830710835352892281 : Int) * 55446890128768735669595941975782529230114121 + (-23154085198728391166531425319235762372557002 : Int) * 1604509416404629581060776268527628025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G013082F03LogArgument.num = (55446890128768735669595941975782529230114121 : Int) ∧ q11EdgeS003G013082F03LogArgument.den = (1604509416404629581060776268527628025000000 : Nat) := N3.canonical hInt2 (670027618200338258605118830710835352892281) (-23154085198728391166531425319235762372557002) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 55446890128768735669595941975782529230114121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (55446890128768735669595941975782529230114121 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 55446890128768735669595941975782529230114121 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1604509416404629581060776268527628025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1604509416404629581060776268527628025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1604509416404629581060776268527628025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51344301324948146593944840592884096800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55446890128768735669595941975782529230114121 : Int) * 1 * (51344301324948146593944840592884096800000000 : Int) = (55446890128768735669595941975782529230114121 : Int) * 1604509416404629581060776268527628025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G013082F03LogArgument / pow2z (5 : Int)) = N3.frac (55446890128768735669595941975782529230114121) (51344301324948146593944840592884096800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (51344301324948146593944840592884096800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51344301324948146593944840592884096799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (55446890128768735669595941975782529230114121 : Int) * 3 ≤ (4 : Int) * 51344301324948146593944840592884096800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39036534913486379366991536444188799509657637 rfl
  have hBridge42 : (q11EdgeS003G013082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (51344301324948146593944840592884096800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51344301324948146593944840592884096799999999 rfl
  have hInt45 : (2 : Int) * 51344301324948146593944840592884096800000000 ≤ (55446890128768735669595941975782529230114121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63652067736409913820898144741579394090342363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G013082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G013082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G013082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 55446890128768735669595941975782529230114121 : Int) - (Nat.log2 1604509416404629581060776268527628025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G013082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G013082F03LogDown_exact : rdn (q11EdgeS003G013082F03LogArgument / pow2z q11EdgeS003G013082F03LogK) = q11EdgeS003G013082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G013082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G013082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F03LogArgument = N3.frac (55446890128768735669595941975782529230114121) (1604509416404629581060776268527628025000000) := rfl
  have hInt10 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51344301324948146593944840592884096800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55446890128768735669595941975782529230114121 : Int) * 1 * (51344301324948146593944840592884096800000000 : Int) = (55446890128768735669595941975782529230114121 : Int) * 1604509416404629581060776268527628025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F03LogArgument / pow2z q11EdgeS003G013082F03LogK) = N3.frac (55446890128768735669595941975782529230114121) (51344301324948146593944840592884096800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51344301324948146593944840592884096800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1187366442767 : Int) * 51344301324948146593944840592884096800000000 ≤ (55446890128768735669595941975782529230114121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38893030752974917411041014643389413353424896 rfl
  have hInt18 : (55446890128768735669595941975782529230114121 : Int) * 1099511627776 < ((1187366442767 : Int)+1) * 51344301324948146593944840592884096800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12451270571973229182903825949494683446575103 rfl
  have hBridge19 : (rdn (q11EdgeS003G013082F03LogArgument / pow2z q11EdgeS003G013082F03LogK)) = N3.frac (1187366442767) 1099511627776 := root129_rdn_cert (1187366442767 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082F03LogDown = N3.frac (1187366442767) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1187366442767 : Int) * 1099511627776 = (1187366442767 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G013082F03LogArgument / pow2z q11EdgeS003G013082F03LogK)) = q11EdgeS003G013082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082F03LogUp_exact : rup (q11EdgeS003G013082F03LogArgument / pow2z q11EdgeS003G013082F03LogK) = q11EdgeS003G013082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G013082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G013082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F03LogArgument = N3.frac (55446890128768735669595941975782529230114121) (1604509416404629581060776268527628025000000) := rfl
  have hInt10 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51344301324948146593944840592884096800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55446890128768735669595941975782529230114121 : Int) * 1 * (51344301324948146593944840592884096800000000 : Int) = (55446890128768735669595941975782529230114121 : Int) * 1604509416404629581060776268527628025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F03LogArgument / pow2z q11EdgeS003G013082F03LogK) = N3.frac (55446890128768735669595941975782529230114121) (51344301324948146593944840592884096800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51344301324948146593944840592884096800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1187366442768 : Int)-1) * 51344301324948146593944840592884096800000000 < (55446890128768735669595941975782529230114121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38893030752974917411041014643389413353424895 rfl
  have hInt18 : (55446890128768735669595941975782529230114121 : Int) * 1099511627776 ≤ (1187366442768 : Int) * 51344301324948146593944840592884096800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12451270571973229182903825949494683446575104 rfl
  have hBridge19 : (rup (q11EdgeS003G013082F03LogArgument / pow2z q11EdgeS003G013082F03LogK)) = N3.frac (1187366442768) 1099511627776 := root129_rup_cert (1187366442768 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082F03LogUp = N3.frac (74210402673) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1187366442768 : Int) * 68719476736 = (74210402673 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G013082F03LogArgument / pow2z q11EdgeS003G013082F03LogK)) = q11EdgeS003G013082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082F03LogY_exact : logCoordinate q11EdgeS003G013082F03LogDown = q11EdgeS003G013082F03LogY := by
  have hBridge1 : q11EdgeS003G013082F03LogDown = N3.frac (1187366442767) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1187366442767 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (87854814991 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G013082F03LogDown - (1 : Rat)) = N3.frac (87854814991) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1187366442767 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2286878070543 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G013082F03LogDown + (1 : Rat)) = N3.frac (2286878070543) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87854814991 : Int) * 1099511627776 * (2286878070543 : Int) = (87854814991 : Int) * 1099511627776 * (2286878070543 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G013082F03LogDown - (1 : Rat)) / (q11EdgeS003G013082F03LogDown + (1 : Rat))) = N3.frac (87854814991) (2286878070543) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G013082F03LogDown = ((q11EdgeS003G013082F03LogDown - (1 : Rat)) / (q11EdgeS003G013082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G013082F03LogDown = N3.frac (87854814991) (2286878070543) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G013082F03LogY = N3.frac (87854814991) (2286878070543) := rfl
  have hInt23 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87854814991 : Int) * 2286878070543 = (87854814991 : Int) * 2286878070543 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G013082F03LogDown = q11EdgeS003G013082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G013082F03LogH0 : Rat := ((502323346835638828145138025170225430150780279040966054600988141040222937196250710053646223839864642032174905522887856961393796 : Rat) / 502076129884130336115806176389309073045710060499378340380272098459537473737998526711526206300518957344802014968861368568986955)
def q11EdgeS003G013082F03LogH1 : Rat := ((32029275103046739831192150083473098983451906374028422821584145860895989256624193401038626109736879961 : Rat) / 96002723648782285501650291896101943951753940309699794380908805267920633740670793739566509772338618795)
def q11EdgeS003G013082F03LogH2 : Rat := ((3675239467059340102586910354637017747245693973091750351757859803550700560416 : Rat) / 18356823595878697689926137191751514535927359633033646839354956707306047762955)
def q11EdgeS003G013082F03LogH3 : Rat := ((100401987130342498181791156167044948870741906762365 : Rat) / 702007109221183314156117356312203865761607355248559)
def q11EdgeS003G013082F03LogH4 : Rat := ((2133236689684783143423484 : Rat) / 19175974801611739775821113)
def q11EdgeS003G013082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082F03LogP1 : Rat := ((7718468517102838330081 : Rat) / 5229811309530474484314849)
def q11EdgeS003G013082F03LogP2 : Rat := ((59574756249507688115152680841887848709466561 : Rat) / 27350926333292856395692884012163786977724961892801)
def q11EdgeS003G013082F03LogP3 : Rat := ((459825880525900655913943026950393687239006838499527149069549921441 : Rat) / 143040183863989852129294575520141671708524880257405040306662000316670502049)
def q11EdgeS003G013082F03LogP4 : Rat := ((3549151582188255341422728156370988673445571802127487482276317543720617039844257177166721 : Rat) / 748073171289212614298573703086508654169511223192465930240847833256524418758473717451167608615625601)
def q11EdgeS003G013082F03LogP5 : Rat := ((27394014749545775641844992466281670918453652184076073784836325031647881246661945569201124147040481550566434401 : Rat) / 3912281531564651969733554621215395374382156315579571483482639728256136158997391117232671737406641226063392324432685988849249)
def q11EdgeS003G013082F03LogP6 : Rat := ((211439840401419864072983613165372486009323421443091619358634188602652708998278545800855032507807596205075976062030594990449271516481 : Rat) / 20460494199844022863912936069017076167043782240040223042234677833452108067775977850979170660358285259483715695641707171707473018981082867965713198401)
theorem q11EdgeS003G013082F03LogH6_exact : hsum (q11EdgeS003G013082F03LogY ^ 2) 6 0 = q11EdgeS003G013082F03LogH6 := by
  have hBridge1 : q11EdgeS003G013082F03LogY = N3.frac (87854814991) (2286878070543) := rfl
  have hInt2 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87854814991 : Int) * (87854814991 : Int) * (5229811309530474484314849 : Int) = (7718468517102838330081 : Int) * 2286878070543 * 2286878070543 := rfl
  have hBridge6 : (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) = N3.frac (7718468517102838330081) (5229811309530474484314849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F03LogY ^ 2) = (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) := pow_two q11EdgeS003G013082F03LogY
  have hBridge8 : (q11EdgeS003G013082F03LogY ^ 2) = N3.frac (7718468517102838330081) (5229811309530474484314849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G013082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G013082F03LogH5_exact : hsum (q11EdgeS003G013082F03LogY ^ 2) 5 1 = q11EdgeS003G013082F03LogH5 := by
  have hBridge1 : q11EdgeS003G013082F03LogY = N3.frac (87854814991) (2286878070543) := rfl
  have hInt2 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87854814991 : Int) * (87854814991 : Int) * (5229811309530474484314849 : Int) = (7718468517102838330081 : Int) * 2286878070543 * 2286878070543 := rfl
  have hBridge6 : (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) = N3.frac (7718468517102838330081) (5229811309530474484314849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F03LogY ^ 2) = (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) := pow_two q11EdgeS003G013082F03LogY
  have hBridge8 : (q11EdgeS003G013082F03LogY ^ 2) = N3.frac (7718468517102838330081) (5229811309530474484314849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7718468517102838330081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5229811309530474484314849 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G013082F03LogY ^ 2) * q11EdgeS003G013082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082F03LogY ^ 2) * q11EdgeS003G013082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082F03LogY ^ 2) * q11EdgeS003G013082F03LogH6)) = q11EdgeS003G013082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F03LogY ^ 2) 5 0 q11EdgeS003G013082F03LogH6 q11EdgeS003G013082F03LogH5 q11EdgeS003G013082F03LogH6_exact hBridge32
theorem q11EdgeS003G013082F03LogH4_exact : hsum (q11EdgeS003G013082F03LogY ^ 2) 4 2 = q11EdgeS003G013082F03LogH4 := by
  have hBridge1 : q11EdgeS003G013082F03LogY = N3.frac (87854814991) (2286878070543) := rfl
  have hInt2 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87854814991 : Int) * (87854814991 : Int) * (5229811309530474484314849 : Int) = (7718468517102838330081 : Int) * 2286878070543 * 2286878070543 := rfl
  have hBridge6 : (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) = N3.frac (7718468517102838330081) (5229811309530474484314849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F03LogY ^ 2) = (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) := pow_two q11EdgeS003G013082F03LogY
  have hBridge8 : (q11EdgeS003G013082F03LogY ^ 2) = N3.frac (7718468517102838330081) (5229811309530474484314849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F03LogH4 = N3.frac (2133236689684783143423484) (19175974801611739775821113) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57527924404835219327463339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7718468517102838330081 : Int) * (1 : Int) * (57527924404835219327463339 : Int) = (7718468517102838330081 : Int) * 5229811309530474484314849 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G013082F03LogY ^ 2) * q11EdgeS003G013082F03LogH5) = N3.frac (7718468517102838330081) (57527924404835219327463339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57527924404835219327463339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19175974801611739775821113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57527924404835219327463339 + (7718468517102838330081 : Int) * 9) * (19175974801611739775821113 : Int) = (2133236689684783143423484 : Int) * 9 * 57527924404835219327463339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082F03LogY ^ 2) * q11EdgeS003G013082F03LogH5)) = N3.frac (2133236689684783143423484) (19175974801611739775821113) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19175974801611739775821113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19175974801611739775821113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2133236689684783143423484 : Int) * 19175974801611739775821113 = (2133236689684783143423484 : Int) * 19175974801611739775821113 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082F03LogY ^ 2) * q11EdgeS003G013082F03LogH5)) = q11EdgeS003G013082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F03LogY ^ 2) 4 1 q11EdgeS003G013082F03LogH5 q11EdgeS003G013082F03LogH4 q11EdgeS003G013082F03LogH5_exact hBridge32
theorem q11EdgeS003G013082F03LogH3_exact : hsum (q11EdgeS003G013082F03LogY ^ 2) 3 3 = q11EdgeS003G013082F03LogH3 := by
  have hBridge1 : q11EdgeS003G013082F03LogY = N3.frac (87854814991) (2286878070543) := rfl
  have hInt2 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87854814991 : Int) * (87854814991 : Int) * (5229811309530474484314849 : Int) = (7718468517102838330081 : Int) * 2286878070543 * 2286878070543 := rfl
  have hBridge6 : (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) = N3.frac (7718468517102838330081) (5229811309530474484314849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F03LogY ^ 2) = (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) := pow_two q11EdgeS003G013082F03LogY
  have hBridge8 : (q11EdgeS003G013082F03LogY ^ 2) = N3.frac (7718468517102838330081) (5229811309530474484314849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F03LogH3 = N3.frac (100401987130342498181791156167044948870741906762365) (702007109221183314156117356312203865761607355248559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F03LogH4 = N3.frac (2133236689684783143423484) (19175974801611739775821113) := rfl
  have hInt19 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19175974801611739775821113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100286729888740473450873908044600552251658193606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7718468517102838330081 : Int) * (2133236689684783143423484 : Int) * (100286729888740473450873908044600552251658193606937 : Int) = (16465320228860675845321160349199517011959022204 : Int) * 5229811309530474484314849 * 19175974801611739775821113 := rfl
  have hBridge23 : ((q11EdgeS003G013082F03LogY ^ 2) * q11EdgeS003G013082F03LogH4) = N3.frac (16465320228860675845321160349199517011959022204) (100286729888740473450873908044600552251658193606937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100286729888740473450873908044600552251658193606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (702007109221183314156117356312203865761607355248559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100286729888740473450873908044600552251658193606937 + (16465320228860675845321160349199517011959022204 : Int) * 7) * (702007109221183314156117356312203865761607355248559 : Int) = (100401987130342498181791156167044948870741906762365 : Int) * 7 * 100286729888740473450873908044600552251658193606937 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082F03LogY ^ 2) * q11EdgeS003G013082F03LogH4)) = N3.frac (100401987130342498181791156167044948870741906762365) (702007109221183314156117356312203865761607355248559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (702007109221183314156117356312203865761607355248559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (702007109221183314156117356312203865761607355248559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100401987130342498181791156167044948870741906762365 : Int) * 702007109221183314156117356312203865761607355248559 = (100401987130342498181791156167044948870741906762365 : Int) * 702007109221183314156117356312203865761607355248559 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082F03LogY ^ 2) * q11EdgeS003G013082F03LogH4)) = q11EdgeS003G013082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F03LogY ^ 2) 3 2 q11EdgeS003G013082F03LogH4 q11EdgeS003G013082F03LogH3 q11EdgeS003G013082F03LogH4_exact hBridge32
theorem q11EdgeS003G013082F03LogH2_exact : hsum (q11EdgeS003G013082F03LogY ^ 2) 2 4 = q11EdgeS003G013082F03LogH2 := by
  have hBridge1 : q11EdgeS003G013082F03LogY = N3.frac (87854814991) (2286878070543) := rfl
  have hInt2 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87854814991 : Int) * (87854814991 : Int) * (5229811309530474484314849 : Int) = (7718468517102838330081 : Int) * 2286878070543 * 2286878070543 := rfl
  have hBridge6 : (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) = N3.frac (7718468517102838330081) (5229811309530474484314849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F03LogY ^ 2) = (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) := pow_two q11EdgeS003G013082F03LogY
  have hBridge8 : (q11EdgeS003G013082F03LogY ^ 2) = N3.frac (7718468517102838330081) (5229811309530474484314849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F03LogH2 = N3.frac (3675239467059340102586910354637017747245693973091750351757859803550700560416) (18356823595878697689926137191751514535927359633033646839354956707306047762955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F03LogH3 = N3.frac (100401987130342498181791156167044948870741906762365) (702007109221183314156117356312203865761607355248559) := rfl
  have hInt19 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (702007109221183314156117356312203865761607355248559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3671364719175739537985227438350302907185471926606729367870991341461209552591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7718468517102838330081 : Int) * (100401987130342498181791156167044948870741906762365 : Int) * (3671364719175739537985227438350302907185471926606729367870991341461209552591 : Int) = (774949576720112920336583257342968012044409297004196777373692417898201565 : Int) * 5229811309530474484314849 * 702007109221183314156117356312203865761607355248559 := rfl
  have hBridge23 : ((q11EdgeS003G013082F03LogY ^ 2) * q11EdgeS003G013082F03LogH3) = N3.frac (774949576720112920336583257342968012044409297004196777373692417898201565) (3671364719175739537985227438350302907185471926606729367870991341461209552591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3671364719175739537985227438350302907185471926606729367870991341461209552591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18356823595878697689926137191751514535927359633033646839354956707306047762955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3671364719175739537985227438350302907185471926606729367870991341461209552591 + (774949576720112920336583257342968012044409297004196777373692417898201565 : Int) * 5) * (18356823595878697689926137191751514535927359633033646839354956707306047762955 : Int) = (3675239467059340102586910354637017747245693973091750351757859803550700560416 : Int) * 5 * 3671364719175739537985227438350302907185471926606729367870991341461209552591 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082F03LogY ^ 2) * q11EdgeS003G013082F03LogH3)) = N3.frac (3675239467059340102586910354637017747245693973091750351757859803550700560416) (18356823595878697689926137191751514535927359633033646839354956707306047762955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18356823595878697689926137191751514535927359633033646839354956707306047762955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18356823595878697689926137191751514535927359633033646839354956707306047762955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3675239467059340102586910354637017747245693973091750351757859803550700560416 : Int) * 18356823595878697689926137191751514535927359633033646839354956707306047762955 = (3675239467059340102586910354637017747245693973091750351757859803550700560416 : Int) * 18356823595878697689926137191751514535927359633033646839354956707306047762955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082F03LogY ^ 2) * q11EdgeS003G013082F03LogH3)) = q11EdgeS003G013082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F03LogY ^ 2) 2 3 q11EdgeS003G013082F03LogH3 q11EdgeS003G013082F03LogH2 q11EdgeS003G013082F03LogH3_exact hBridge32
theorem q11EdgeS003G013082F03LogH1_exact : hsum (q11EdgeS003G013082F03LogY ^ 2) 1 5 = q11EdgeS003G013082F03LogH1 := by
  have hBridge1 : q11EdgeS003G013082F03LogY = N3.frac (87854814991) (2286878070543) := rfl
  have hInt2 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87854814991 : Int) * (87854814991 : Int) * (5229811309530474484314849 : Int) = (7718468517102838330081 : Int) * 2286878070543 * 2286878070543 := rfl
  have hBridge6 : (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) = N3.frac (7718468517102838330081) (5229811309530474484314849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F03LogY ^ 2) = (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) := pow_two q11EdgeS003G013082F03LogY
  have hBridge8 : (q11EdgeS003G013082F03LogY ^ 2) = N3.frac (7718468517102838330081) (5229811309530474484314849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F03LogH1 = N3.frac (32029275103046739831192150083473098983451906374028422821584145860895989256624193401038626109736879961) (96002723648782285501650291896101943951753940309699794380908805267920633740670793739566509772338618795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F03LogH2 = N3.frac (3675239467059340102586910354637017747245693973091750351757859803550700560416) (18356823595878697689926137191751514535927359633033646839354956707306047762955) := rfl
  have hInt19 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18356823595878697689926137191751514535927359633033646839354956707306047762955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (96002723648782285501650291896101943951753940309699794380908805267920633740670793739566509772338618795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7718468517102838330081 : Int) * (3675239467059340102586910354637017747245693973091750351757859803550700560416 : Int) * (96002723648782285501650291896101943951753940309699794380908805267920633740670793739566509772338618795 : Int) = (28367220119311330642052784772450999533926270795158027947877438255778009733928821183122852290673696 : Int) * 5229811309530474484314849 * 18356823595878697689926137191751514535927359633033646839354956707306047762955 := rfl
  have hBridge23 : ((q11EdgeS003G013082F03LogY ^ 2) * q11EdgeS003G013082F03LogH2) = N3.frac (28367220119311330642052784772450999533926270795158027947877438255778009733928821183122852290673696) (96002723648782285501650291896101943951753940309699794380908805267920633740670793739566509772338618795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96002723648782285501650291896101943951753940309699794380908805267920633740670793739566509772338618795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96002723648782285501650291896101943951753940309699794380908805267920633740670793739566509772338618795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 96002723648782285501650291896101943951753940309699794380908805267920633740670793739566509772338618795 + (28367220119311330642052784772450999533926270795158027947877438255778009733928821183122852290673696 : Int) * 3) * (96002723648782285501650291896101943951753940309699794380908805267920633740670793739566509772338618795 : Int) = (32029275103046739831192150083473098983451906374028422821584145860895989256624193401038626109736879961 : Int) * 3 * 96002723648782285501650291896101943951753940309699794380908805267920633740670793739566509772338618795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082F03LogY ^ 2) * q11EdgeS003G013082F03LogH2)) = N3.frac (32029275103046739831192150083473098983451906374028422821584145860895989256624193401038626109736879961) (96002723648782285501650291896101943951753940309699794380908805267920633740670793739566509772338618795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96002723648782285501650291896101943951753940309699794380908805267920633740670793739566509772338618795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96002723648782285501650291896101943951753940309699794380908805267920633740670793739566509772338618795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32029275103046739831192150083473098983451906374028422821584145860895989256624193401038626109736879961 : Int) * 96002723648782285501650291896101943951753940309699794380908805267920633740670793739566509772338618795 = (32029275103046739831192150083473098983451906374028422821584145860895989256624193401038626109736879961 : Int) * 96002723648782285501650291896101943951753940309699794380908805267920633740670793739566509772338618795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082F03LogY ^ 2) * q11EdgeS003G013082F03LogH2)) = q11EdgeS003G013082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F03LogY ^ 2) 1 4 q11EdgeS003G013082F03LogH2 q11EdgeS003G013082F03LogH1 q11EdgeS003G013082F03LogH2_exact hBridge32
theorem q11EdgeS003G013082F03LogH0_exact : hsum (q11EdgeS003G013082F03LogY ^ 2) 0 6 = q11EdgeS003G013082F03LogH0 := by
  have hBridge1 : q11EdgeS003G013082F03LogY = N3.frac (87854814991) (2286878070543) := rfl
  have hInt2 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87854814991 : Int) * (87854814991 : Int) * (5229811309530474484314849 : Int) = (7718468517102838330081 : Int) * 2286878070543 * 2286878070543 := rfl
  have hBridge6 : (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) = N3.frac (7718468517102838330081) (5229811309530474484314849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F03LogY ^ 2) = (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) := pow_two q11EdgeS003G013082F03LogY
  have hBridge8 : (q11EdgeS003G013082F03LogY ^ 2) = N3.frac (7718468517102838330081) (5229811309530474484314849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F03LogH0 = N3.frac (502323346835638828145138025170225430150780279040966054600988141040222937196250710053646223839864642032174905522887856961393796) (502076129884130336115806176389309073045710060499378340380272098459537473737998526711526206300518957344802014968861368568986955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F03LogH1 = N3.frac (32029275103046739831192150083473098983451906374028422821584145860895989256624193401038626109736879961) (96002723648782285501650291896101943951753940309699794380908805267920633740670793739566509772338618795) := rfl
  have hInt19 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96002723648782285501650291896101943951753940309699794380908805267920633740670793739566509772338618795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (502076129884130336115806176389309073045710060499378340380272098459537473737998526711526206300518957344802014968861368568986955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7718468517102838330081 : Int) * (32029275103046739831192150083473098983451906374028422821584145860895989256624193401038626109736879961 : Int) * (502076129884130336115806176389309073045710060499378340380272098459537473737998526711526206300518957344802014968861368568986955 : Int) = (247216951508492029331848780916357105070218541587714220716042580685463458252183342120017539345684687372890554026488392406841 : Int) * 5229811309530474484314849 * 96002723648782285501650291896101943951753940309699794380908805267920633740670793739566509772338618795 := rfl
  have hBridge23 : ((q11EdgeS003G013082F03LogY ^ 2) * q11EdgeS003G013082F03LogH1) = N3.frac (247216951508492029331848780916357105070218541587714220716042580685463458252183342120017539345684687372890554026488392406841) (502076129884130336115806176389309073045710060499378340380272098459537473737998526711526206300518957344802014968861368568986955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (502076129884130336115806176389309073045710060499378340380272098459537473737998526711526206300518957344802014968861368568986955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (502076129884130336115806176389309073045710060499378340380272098459537473737998526711526206300518957344802014968861368568986955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 502076129884130336115806176389309073045710060499378340380272098459537473737998526711526206300518957344802014968861368568986955 + (247216951508492029331848780916357105070218541587714220716042580685463458252183342120017539345684687372890554026488392406841 : Int) * 1) * (502076129884130336115806176389309073045710060499378340380272098459537473737998526711526206300518957344802014968861368568986955 : Int) = (502323346835638828145138025170225430150780279040966054600988141040222937196250710053646223839864642032174905522887856961393796 : Int) * 1 * 502076129884130336115806176389309073045710060499378340380272098459537473737998526711526206300518957344802014968861368568986955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082F03LogY ^ 2) * q11EdgeS003G013082F03LogH1)) = N3.frac (502323346835638828145138025170225430150780279040966054600988141040222937196250710053646223839864642032174905522887856961393796) (502076129884130336115806176389309073045710060499378340380272098459537473737998526711526206300518957344802014968861368568986955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (502076129884130336115806176389309073045710060499378340380272098459537473737998526711526206300518957344802014968861368568986955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (502076129884130336115806176389309073045710060499378340380272098459537473737998526711526206300518957344802014968861368568986955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (502323346835638828145138025170225430150780279040966054600988141040222937196250710053646223839864642032174905522887856961393796 : Int) * 502076129884130336115806176389309073045710060499378340380272098459537473737998526711526206300518957344802014968861368568986955 = (502323346835638828145138025170225430150780279040966054600988141040222937196250710053646223839864642032174905522887856961393796 : Int) * 502076129884130336115806176389309073045710060499378340380272098459537473737998526711526206300518957344802014968861368568986955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082F03LogY ^ 2) * q11EdgeS003G013082F03LogH1)) = q11EdgeS003G013082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F03LogY ^ 2) 0 5 q11EdgeS003G013082F03LogH1 q11EdgeS003G013082F03LogH0 q11EdgeS003G013082F03LogH1_exact hBridge32
theorem q11EdgeS003G013082F03LogP0_exact : (q11EdgeS003G013082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G013082F03LogP0 := by
  have hBridge1 : q11EdgeS003G013082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G013082F03LogP1_exact : (q11EdgeS003G013082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G013082F03LogP1 := by
  have hBridge1 : q11EdgeS003G013082F03LogP1 = N3.frac (7718468517102838330081) (5229811309530474484314849) := rfl
  have hBridge2 : q11EdgeS003G013082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082F03LogY = N3.frac (87854814991) (2286878070543) := rfl
  have hInt4 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (87854814991 : Int) * (87854814991 : Int) * (5229811309530474484314849 : Int) = (7718468517102838330081 : Int) * 2286878070543 * 2286878070543 := rfl
  have hBridge8 : (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) = N3.frac (7718468517102838330081) (5229811309530474484314849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F03LogY ^ 2) = (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) := pow_two q11EdgeS003G013082F03LogY
  have hBridge10 : (q11EdgeS003G013082F03LogY ^ 2) = N3.frac (7718468517102838330081) (5229811309530474484314849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7718468517102838330081 : Int) * (5229811309530474484314849 : Int) = (7718468517102838330081 : Int) * 1 * 5229811309530474484314849 := rfl
  have hBridge15 : (q11EdgeS003G013082F03LogP0 * (q11EdgeS003G013082F03LogY ^ 2)) = N3.frac (7718468517102838330081) (5229811309530474484314849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7718468517102838330081 : Int) * 5229811309530474484314849 = (7718468517102838330081 : Int) * 5229811309530474484314849 := rfl
  have hBridge19 : (q11EdgeS003G013082F03LogP0 * (q11EdgeS003G013082F03LogY ^ 2)) = q11EdgeS003G013082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F03LogY ^ 2) 0 q11EdgeS003G013082F03LogP0 q11EdgeS003G013082F03LogP1 q11EdgeS003G013082F03LogP0_exact hBridge19
theorem q11EdgeS003G013082F03LogP2_exact : (q11EdgeS003G013082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G013082F03LogP2 := by
  have hBridge1 : q11EdgeS003G013082F03LogP2 = N3.frac (59574756249507688115152680841887848709466561) (27350926333292856395692884012163786977724961892801) := rfl
  have hBridge2 : q11EdgeS003G013082F03LogP1 = N3.frac (7718468517102838330081) (5229811309530474484314849) := rfl
  have hBridge3 : q11EdgeS003G013082F03LogY = N3.frac (87854814991) (2286878070543) := rfl
  have hInt4 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (87854814991 : Int) * (87854814991 : Int) * (5229811309530474484314849 : Int) = (7718468517102838330081 : Int) * 2286878070543 * 2286878070543 := rfl
  have hBridge8 : (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) = N3.frac (7718468517102838330081) (5229811309530474484314849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F03LogY ^ 2) = (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) := pow_two q11EdgeS003G013082F03LogY
  have hBridge10 : (q11EdgeS003G013082F03LogY ^ 2) = N3.frac (7718468517102838330081) (5229811309530474484314849) := hBridge9.trans hBridge8
  have hInt11 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27350926333292856395692884012163786977724961892801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7718468517102838330081 : Int) * (7718468517102838330081 : Int) * (27350926333292856395692884012163786977724961892801 : Int) = (59574756249507688115152680841887848709466561 : Int) * 5229811309530474484314849 * 5229811309530474484314849 := rfl
  have hBridge15 : (q11EdgeS003G013082F03LogP1 * (q11EdgeS003G013082F03LogY ^ 2)) = N3.frac (59574756249507688115152680841887848709466561) (27350926333292856395692884012163786977724961892801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27350926333292856395692884012163786977724961892801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27350926333292856395692884012163786977724961892801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59574756249507688115152680841887848709466561 : Int) * 27350926333292856395692884012163786977724961892801 = (59574756249507688115152680841887848709466561 : Int) * 27350926333292856395692884012163786977724961892801 := rfl
  have hBridge19 : (q11EdgeS003G013082F03LogP1 * (q11EdgeS003G013082F03LogY ^ 2)) = q11EdgeS003G013082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F03LogY ^ 2) 1 q11EdgeS003G013082F03LogP1 q11EdgeS003G013082F03LogP2 q11EdgeS003G013082F03LogP1_exact hBridge19
theorem q11EdgeS003G013082F03LogP3_exact : (q11EdgeS003G013082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G013082F03LogP3 := by
  have hBridge1 : q11EdgeS003G013082F03LogP3 = N3.frac (459825880525900655913943026950393687239006838499527149069549921441) (143040183863989852129294575520141671708524880257405040306662000316670502049) := rfl
  have hBridge2 : q11EdgeS003G013082F03LogP2 = N3.frac (59574756249507688115152680841887848709466561) (27350926333292856395692884012163786977724961892801) := rfl
  have hBridge3 : q11EdgeS003G013082F03LogY = N3.frac (87854814991) (2286878070543) := rfl
  have hInt4 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (87854814991 : Int) * (87854814991 : Int) * (5229811309530474484314849 : Int) = (7718468517102838330081 : Int) * 2286878070543 * 2286878070543 := rfl
  have hBridge8 : (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) = N3.frac (7718468517102838330081) (5229811309530474484314849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F03LogY ^ 2) = (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) := pow_two q11EdgeS003G013082F03LogY
  have hBridge10 : (q11EdgeS003G013082F03LogY ^ 2) = N3.frac (7718468517102838330081) (5229811309530474484314849) := hBridge9.trans hBridge8
  have hInt11 : (27350926333292856395692884012163786977724961892801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (143040183863989852129294575520141671708524880257405040306662000316670502049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59574756249507688115152680841887848709466561 : Int) * (7718468517102838330081 : Int) * (143040183863989852129294575520141671708524880257405040306662000316670502049 : Int) = (459825880525900655913943026950393687239006838499527149069549921441 : Int) * 27350926333292856395692884012163786977724961892801 * 5229811309530474484314849 := rfl
  have hBridge15 : (q11EdgeS003G013082F03LogP2 * (q11EdgeS003G013082F03LogY ^ 2)) = N3.frac (459825880525900655913943026950393687239006838499527149069549921441) (143040183863989852129294575520141671708524880257405040306662000316670502049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (143040183863989852129294575520141671708524880257405040306662000316670502049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (143040183863989852129294575520141671708524880257405040306662000316670502049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (459825880525900655913943026950393687239006838499527149069549921441 : Int) * 143040183863989852129294575520141671708524880257405040306662000316670502049 = (459825880525900655913943026950393687239006838499527149069549921441 : Int) * 143040183863989852129294575520141671708524880257405040306662000316670502049 := rfl
  have hBridge19 : (q11EdgeS003G013082F03LogP2 * (q11EdgeS003G013082F03LogY ^ 2)) = q11EdgeS003G013082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F03LogY ^ 2) 2 q11EdgeS003G013082F03LogP2 q11EdgeS003G013082F03LogP3 q11EdgeS003G013082F03LogP2_exact hBridge19
theorem q11EdgeS003G013082F03LogP4_exact : (q11EdgeS003G013082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G013082F03LogP4 := by
  have hBridge1 : q11EdgeS003G013082F03LogP4 = N3.frac (3549151582188255341422728156370988673445571802127487482276317543720617039844257177166721) (748073171289212614298573703086508654169511223192465930240847833256524418758473717451167608615625601) := rfl
  have hBridge2 : q11EdgeS003G013082F03LogP3 = N3.frac (459825880525900655913943026950393687239006838499527149069549921441) (143040183863989852129294575520141671708524880257405040306662000316670502049) := rfl
  have hBridge3 : q11EdgeS003G013082F03LogY = N3.frac (87854814991) (2286878070543) := rfl
  have hInt4 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (87854814991 : Int) * (87854814991 : Int) * (5229811309530474484314849 : Int) = (7718468517102838330081 : Int) * 2286878070543 * 2286878070543 := rfl
  have hBridge8 : (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) = N3.frac (7718468517102838330081) (5229811309530474484314849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F03LogY ^ 2) = (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) := pow_two q11EdgeS003G013082F03LogY
  have hBridge10 : (q11EdgeS003G013082F03LogY ^ 2) = N3.frac (7718468517102838330081) (5229811309530474484314849) := hBridge9.trans hBridge8
  have hInt11 : (143040183863989852129294575520141671708524880257405040306662000316670502049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (748073171289212614298573703086508654169511223192465930240847833256524418758473717451167608615625601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (459825880525900655913943026950393687239006838499527149069549921441 : Int) * (7718468517102838330081 : Int) * (748073171289212614298573703086508654169511223192465930240847833256524418758473717451167608615625601 : Int) = (3549151582188255341422728156370988673445571802127487482276317543720617039844257177166721 : Int) * 143040183863989852129294575520141671708524880257405040306662000316670502049 * 5229811309530474484314849 := rfl
  have hBridge15 : (q11EdgeS003G013082F03LogP3 * (q11EdgeS003G013082F03LogY ^ 2)) = N3.frac (3549151582188255341422728156370988673445571802127487482276317543720617039844257177166721) (748073171289212614298573703086508654169511223192465930240847833256524418758473717451167608615625601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (748073171289212614298573703086508654169511223192465930240847833256524418758473717451167608615625601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (748073171289212614298573703086508654169511223192465930240847833256524418758473717451167608615625601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3549151582188255341422728156370988673445571802127487482276317543720617039844257177166721 : Int) * 748073171289212614298573703086508654169511223192465930240847833256524418758473717451167608615625601 = (3549151582188255341422728156370988673445571802127487482276317543720617039844257177166721 : Int) * 748073171289212614298573703086508654169511223192465930240847833256524418758473717451167608615625601 := rfl
  have hBridge19 : (q11EdgeS003G013082F03LogP3 * (q11EdgeS003G013082F03LogY ^ 2)) = q11EdgeS003G013082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F03LogY ^ 2) 3 q11EdgeS003G013082F03LogP3 q11EdgeS003G013082F03LogP4 q11EdgeS003G013082F03LogP3_exact hBridge19
theorem q11EdgeS003G013082F03LogP5_exact : (q11EdgeS003G013082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G013082F03LogP5 := by
  have hBridge1 : q11EdgeS003G013082F03LogP5 = N3.frac (27394014749545775641844992466281670918453652184076073784836325031647881246661945569201124147040481550566434401) (3912281531564651969733554621215395374382156315579571483482639728256136158997391117232671737406641226063392324432685988849249) := rfl
  have hBridge2 : q11EdgeS003G013082F03LogP4 = N3.frac (3549151582188255341422728156370988673445571802127487482276317543720617039844257177166721) (748073171289212614298573703086508654169511223192465930240847833256524418758473717451167608615625601) := rfl
  have hBridge3 : q11EdgeS003G013082F03LogY = N3.frac (87854814991) (2286878070543) := rfl
  have hInt4 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (87854814991 : Int) * (87854814991 : Int) * (5229811309530474484314849 : Int) = (7718468517102838330081 : Int) * 2286878070543 * 2286878070543 := rfl
  have hBridge8 : (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) = N3.frac (7718468517102838330081) (5229811309530474484314849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F03LogY ^ 2) = (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) := pow_two q11EdgeS003G013082F03LogY
  have hBridge10 : (q11EdgeS003G013082F03LogY ^ 2) = N3.frac (7718468517102838330081) (5229811309530474484314849) := hBridge9.trans hBridge8
  have hInt11 : (748073171289212614298573703086508654169511223192465930240847833256524418758473717451167608615625601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3912281531564651969733554621215395374382156315579571483482639728256136158997391117232671737406641226063392324432685988849249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3549151582188255341422728156370988673445571802127487482276317543720617039844257177166721 : Int) * (7718468517102838330081 : Int) * (3912281531564651969733554621215395374382156315579571483482639728256136158997391117232671737406641226063392324432685988849249 : Int) = (27394014749545775641844992466281670918453652184076073784836325031647881246661945569201124147040481550566434401 : Int) * 748073171289212614298573703086508654169511223192465930240847833256524418758473717451167608615625601 * 5229811309530474484314849 := rfl
  have hBridge15 : (q11EdgeS003G013082F03LogP4 * (q11EdgeS003G013082F03LogY ^ 2)) = N3.frac (27394014749545775641844992466281670918453652184076073784836325031647881246661945569201124147040481550566434401) (3912281531564651969733554621215395374382156315579571483482639728256136158997391117232671737406641226063392324432685988849249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3912281531564651969733554621215395374382156315579571483482639728256136158997391117232671737406641226063392324432685988849249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3912281531564651969733554621215395374382156315579571483482639728256136158997391117232671737406641226063392324432685988849249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27394014749545775641844992466281670918453652184076073784836325031647881246661945569201124147040481550566434401 : Int) * 3912281531564651969733554621215395374382156315579571483482639728256136158997391117232671737406641226063392324432685988849249 = (27394014749545775641844992466281670918453652184076073784836325031647881246661945569201124147040481550566434401 : Int) * 3912281531564651969733554621215395374382156315579571483482639728256136158997391117232671737406641226063392324432685988849249 := rfl
  have hBridge19 : (q11EdgeS003G013082F03LogP4 * (q11EdgeS003G013082F03LogY ^ 2)) = q11EdgeS003G013082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F03LogY ^ 2) 4 q11EdgeS003G013082F03LogP4 q11EdgeS003G013082F03LogP5 q11EdgeS003G013082F03LogP4_exact hBridge19
theorem q11EdgeS003G013082F03LogP6_exact : (q11EdgeS003G013082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G013082F03LogP6 := by
  have hBridge1 : q11EdgeS003G013082F03LogP6 = N3.frac (211439840401419864072983613165372486009323421443091619358634188602652708998278545800855032507807596205075976062030594990449271516481) (20460494199844022863912936069017076167043782240040223042234677833452108067775977850979170660358285259483715695641707171707473018981082867965713198401) := rfl
  have hBridge2 : q11EdgeS003G013082F03LogP5 = N3.frac (27394014749545775641844992466281670918453652184076073784836325031647881246661945569201124147040481550566434401) (3912281531564651969733554621215395374382156315579571483482639728256136158997391117232671737406641226063392324432685988849249) := rfl
  have hBridge3 : q11EdgeS003G013082F03LogY = N3.frac (87854814991) (2286878070543) := rfl
  have hInt4 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (87854814991 : Int) * (87854814991 : Int) * (5229811309530474484314849 : Int) = (7718468517102838330081 : Int) * 2286878070543 * 2286878070543 := rfl
  have hBridge8 : (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) = N3.frac (7718468517102838330081) (5229811309530474484314849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F03LogY ^ 2) = (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) := pow_two q11EdgeS003G013082F03LogY
  have hBridge10 : (q11EdgeS003G013082F03LogY ^ 2) = N3.frac (7718468517102838330081) (5229811309530474484314849) := hBridge9.trans hBridge8
  have hInt11 : (3912281531564651969733554621215395374382156315579571483482639728256136158997391117232671737406641226063392324432685988849249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20460494199844022863912936069017076167043782240040223042234677833452108067775977850979170660358285259483715695641707171707473018981082867965713198401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27394014749545775641844992466281670918453652184076073784836325031647881246661945569201124147040481550566434401 : Int) * (7718468517102838330081 : Int) * (20460494199844022863912936069017076167043782240040223042234677833452108067775977850979170660358285259483715695641707171707473018981082867965713198401 : Int) = (211439840401419864072983613165372486009323421443091619358634188602652708998278545800855032507807596205075976062030594990449271516481 : Int) * 3912281531564651969733554621215395374382156315579571483482639728256136158997391117232671737406641226063392324432685988849249 * 5229811309530474484314849 := rfl
  have hBridge15 : (q11EdgeS003G013082F03LogP5 * (q11EdgeS003G013082F03LogY ^ 2)) = N3.frac (211439840401419864072983613165372486009323421443091619358634188602652708998278545800855032507807596205075976062030594990449271516481) (20460494199844022863912936069017076167043782240040223042234677833452108067775977850979170660358285259483715695641707171707473018981082867965713198401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20460494199844022863912936069017076167043782240040223042234677833452108067775977850979170660358285259483715695641707171707473018981082867965713198401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20460494199844022863912936069017076167043782240040223042234677833452108067775977850979170660358285259483715695641707171707473018981082867965713198401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (211439840401419864072983613165372486009323421443091619358634188602652708998278545800855032507807596205075976062030594990449271516481 : Int) * 20460494199844022863912936069017076167043782240040223042234677833452108067775977850979170660358285259483715695641707171707473018981082867965713198401 = (211439840401419864072983613165372486009323421443091619358634188602652708998278545800855032507807596205075976062030594990449271516481 : Int) * 20460494199844022863912936069017076167043782240040223042234677833452108067775977850979170660358285259483715695641707171707473018981082867965713198401 := rfl
  have hBridge19 : (q11EdgeS003G013082F03LogP5 * (q11EdgeS003G013082F03LogY ^ 2)) = q11EdgeS003G013082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F03LogY ^ 2) 5 q11EdgeS003G013082F03LogP5 q11EdgeS003G013082F03LogP6 q11EdgeS003G013082F03LogP5_exact hBridge19
def q11EdgeS003G013082F03LogPositive : QI := ⟨((3895138224309 : Rat) / 1099511627776), ((3895138224311 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G013082F03LogPositive_exact : logPos q11EdgeS003G013082F03LogArgument q11EdgeS003G013082F03LogK = q11EdgeS003G013082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G013082F03LogArgument q11EdgeS003G013082F03LogK q11EdgeS003G013082F03LogDown q11EdgeS003G013082F03LogUp q11EdgeS003G013082F03LogY q11EdgeS003G013082F03LogH0 q11EdgeS003G013082F03LogP6 q11EdgeS003G013082F03LogPositive
    q11EdgeS003G013082F03LogDown_exact q11EdgeS003G013082F03LogUp_exact q11EdgeS003G013082F03LogY_exact q11EdgeS003G013082F03LogH0_exact q11EdgeS003G013082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F03LogDown = N3.frac (1187366442767) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G013082F03LogUp = N3.frac (74210402673) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G013082F03LogY = N3.frac (87854814991) (2286878070543) := rfl
  have hBridge7 : q11EdgeS003G013082F03LogH0 = N3.frac (502323346835638828145138025170225430150780279040966054600988141040222937196250710053646223839864642032174905522887856961393796) (502076129884130336115806176389309073045710060499378340380272098459537473737998526711526206300518957344802014968861368568986955) := rfl
  have hBridge8 : q11EdgeS003G013082F03LogP6 = N3.frac (211439840401419864072983613165372486009323421443091619358634188602652708998278545800855032507807596205075976062030594990449271516481) (20460494199844022863912936069017076167043782240040223042234677833452108067775977850979170660358285259483715695641707171707473018981082867965713198401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1187366442767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1187366442766 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G013082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2286878070543 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2286878070542 rfl
  have hInt15 : (0 : Int) * 2286878070543 ≤ (87854814991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87854814991 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G013082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (502076129884130336115806176389309073045710060499378340380272098459537473737998526711526206300518957344802014968861368568986955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1148186891175116645212048897666145455379657271598222138099802161426484780498158604668631697423311363192274950362328290778695272638536766565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87854814991 : Int) * (502323346835638828145138025170225430150780279040966054600988141040222937196250710053646223839864642032174905522887856961393796 : Int) * (1148186891175116645212048897666145455379657271598222138099802161426484780498158604668631697423311363192274950362328290778695272638536766565 : Int) = (44131524701904974531987144897489256447660194649435427636881017456873800436771218390615472680417081736219168594066216789383723377075195836 : Int) * 2286878070543 * 502076129884130336115806176389309073045710060499378340380272098459537473737998526711526206300518957344802014968861368568986955 := rfl
  have hBridge21 : (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogH0) = N3.frac (44131524701904974531987144897489256447660194649435427636881017456873800436771218390615472680417081736219168594066216789383723377075195836) (1148186891175116645212048897666145455379657271598222138099802161426484780498158604668631697423311363192274950362328290778695272638536766565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1148186891175116645212048897666145455379657271598222138099802161426484780498158604668631697423311363192274950362328290778695272638536766565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1148186891175116645212048897666145455379657271598222138099802161426484780498158604668631697423311363192274950362328290778695272638536766565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (44131524701904974531987144897489256447660194649435427636881017456873800436771218390615472680417081736219168594066216789383723377075195836 : Int) * (1148186891175116645212048897666145455379657271598222138099802161426484780498158604668631697423311363192274950362328290778695272638536766565 : Int) = (88263049403809949063974289794978512895320389298870855273762034913747600873542436781230945360834163472438337188132433578767446754150391672 : Int) * 1 * 1148186891175116645212048897666145455379657271598222138099802161426484780498158604668631697423311363192274950362328290778695272638536766565 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogH0)) = N3.frac (88263049403809949063974289794978512895320389298870855273762034913747600873542436781230945360834163472438337188132433578767446754150391672) (1148186891175116645212048897666145455379657271598222138099802161426484780498158604668631697423311363192274950362328290778695272638536766565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20460494199844022863912936069017076167043782240040223042234677833452108067775977850979170660358285259483715695641707171707473018981082867965713198401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (46790655498095541658576392300651882227408354693308235749537009642770168399031452101012349383042470571292117842377472331072991496461690004910223022638188232801743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87854814991 : Int) * (211439840401419864072983613165372486009323421443091619358634188602652708998278545800855032507807596205075976062030594990449271516481 : Int) * (46790655498095541658576392300651882227408354693308235749537009642770168399031452101012349383042470571292117842377472331072991496461690004910223022638188232801743 : Int) = (18576008060193309331844343056018511645950845091965936453815400718133454560868722578818638810584727127621383572028442662667572161051164262366671 : Int) * 2286878070543 * 20460494199844022863912936069017076167043782240040223042234677833452108067775977850979170660358285259483715695641707171707473018981082867965713198401 := rfl
  have hBridge31 : (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogP6) = N3.frac (18576008060193309331844343056018511645950845091965936453815400718133454560868722578818638810584727127621383572028442662667572161051164262366671) (46790655498095541658576392300651882227408354693308235749537009642770168399031452101012349383042470571292117842377472331072991496461690004910223022638188232801743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2286878070543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (87854814991 : Int) * (87854814991 : Int) * (5229811309530474484314849 : Int) = (7718468517102838330081 : Int) * 2286878070543 * 2286878070543 := rfl
  have hBridge36 : (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) = N3.frac (7718468517102838330081) (5229811309530474484314849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G013082F03LogY ^ 2) = (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogY) := pow_two q11EdgeS003G013082F03LogY
  have hBridge38 : (q11EdgeS003G013082F03LogY ^ 2) = N3.frac (7718468517102838330081) (5229811309530474484314849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5229811309530474484314849 - (7718468517102838330081 : Int) * 1) * (5229811309530474484314849 : Int) = (5222092841013371645984768 : Int) * 1 * 5229811309530474484314849 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G013082F03LogY ^ 2)) = N3.frac (5222092841013371645984768) (5229811309530474484314849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (46790655498095541658576392300651882227408354693308235749537009642770168399031452101012349383042470571292117842377472331072991496461690004910223022638188232801743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5229811309530474484314849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (46721599048449162537155240076673430077848351969750103642281697806238613513766109761888090613378343023919539936145279807173704873992764849845425254851908758142976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5222092841013371645984768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (18576008060193309331844343056018511645950845091965936453815400718133454560868722578818638810584727127621383572028442662667572161051164262366671 : Int) * 5229811309530474484314849 * (46721599048449162537155240076673430077848351969750103642281697806238613513766109761888090613378343023919539936145279807173704873992764849845425254851908758142976 : Int) = (18576008060193309331844343056018511645950845091965936453815400718133454560868722578818638810584727127621383572028442662667572161051164262366671 : Int) * 46790655498095541658576392300651882227408354693308235749537009642770168399031452101012349383042470571292117842377472331072991496461690004910223022638188232801743 * (5222092841013371645984768 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogP6) / ((1 : Rat) - (q11EdgeS003G013082F03LogY ^ 2))) = N3.frac (18576008060193309331844343056018511645950845091965936453815400718133454560868722578818638810584727127621383572028442662667572161051164262366671) (46721599048449162537155240076673430077848351969750103642281697806238613513766109761888090613378343023919539936145279807173704873992764849845425254851908758142976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (46721599048449162537155240076673430077848351969750103642281697806238613513766109761888090613378343023919539936145279807173704873992764849845425254851908758142976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23360799524224581268577620038336715038924175984875051821140848903119306756883054880944045306689171511959769968072639903586852436996382424922712627425954379071488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (18576008060193309331844343056018511645950845091965936453815400718133454560868722578818638810584727127621383572028442662667572161051164262366671 : Int) * (23360799524224581268577620038336715038924175984875051821140848903119306756883054880944045306689171511959769968072639903586852436996382424922712627425954379071488 : Int) = (18576008060193309331844343056018511645950845091965936453815400718133454560868722578818638810584727127621383572028442662667572161051164262366671 : Int) * 1 * 46721599048449162537155240076673430077848351969750103642281697806238613513766109761888090613378343023919539936145279807173704873992764849845425254851908758142976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogP6) / ((1 : Rat) - (q11EdgeS003G013082F03LogY ^ 2)))) = N3.frac (18576008060193309331844343056018511645950845091965936453815400718133454560868722578818638810584727127621383572028442662667572161051164262366671) (23360799524224581268577620038336715038924175984875051821140848903119306756883054880944045306689171511959769968072639903586852436996382424922712627425954379071488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G013082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G013082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G013082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G013082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((74210402673 : Int) * 1099511627776 - (1187366442767 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G013082F03LogUp - q11EdgeS003G013082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1187366442767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1187366442767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1187366442767 : Int) = (1 : Int) * 1099511627776 * (1187366442767 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G013082F03LogUp - q11EdgeS003G013082F03LogDown) / q11EdgeS003G013082F03LogDown) = N3.frac (1) (1187366442767) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1148186891175116645212048897666145455379657271598222138099802161426484780498158604668631697423311363192274950362328290778695272638536766565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (23360799524224581268577620038336715038924175984875051821140848903119306756883054880944045306689171511959769968072639903586852436996382424922712627425954379071488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8993907816826463788402383714759635289985807754176894951139226827700933101399976129163457443075331032104511437707966362880938188243607233595244361558992435942522880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((88263049403809949063974289794978512895320389298870855273762034913747600873542436781230945360834163472438337188132433578767446754150391672 : Int) * 23360799524224581268577620038336715038924175984875051821140848903119306756883054880944045306689171511959769968072639903586852436996382424922712627425954379071488 - (18576008060193309331844343056018511645950845091965936453815400718133454560868722578818638810584727127621383572028442662667572161051164262366671 : Int) * 1148186891175116645212048897666145455379657271598222138099802161426484780498158604668631697423311363192274950362328290778695272638536766565) * (8993907816826463788402383714759635289985807754176894951139226827700933101399976129163457443075331032104511437707966362880938188243607233595244361558992435942522880 : Int) = (691376757626468205920814833827664875767292217776151090262712119744080931012412176860697943631418479314128030499400758528695807043421983233603391702161929007909809 : Int) * 1148186891175116645212048897666145455379657271598222138099802161426484780498158604668631697423311363192274950362328290778695272638536766565 * 23360799524224581268577620038336715038924175984875051821140848903119306756883054880944045306689171511959769968072639903586852436996382424922712627425954379071488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogP6) / ((1 : Rat) - (q11EdgeS003G013082F03LogY ^ 2))))) = N3.frac (691376757626468205920814833827664875767292217776151090262712119744080931012412176860697943631418479314128030499400758528695807043421983233603391702161929007909809) (8993907816826463788402383714759635289985807754176894951139226827700933101399976129163457443075331032104511437707966362880938188243607233595244361558992435942522880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G013082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (8993907816826463788402383714759635289985807754176894951139226827700933101399976129163457443075331032104511437707966362880938188243607233595244361558992435942522880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (171545177780656123893783258719628053474155573924577616713318382791536962535857698996800564633852596895303944353255584008806957020637650176911246520213936537600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((691376757626468205920814833827664875767292217776151090262712119744080931012412176860697943631418479314128030499400758528695807043421983233603391702161929007909809 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 8993907816826463788402383714759635289985807754176894951139226827700933101399976129163457443075331032104511437707966362880938188243607233595244361558992435942522880) * (171545177780656123893783258719628053474155573924577616713318382791536962535857698996800564633852596895303944353255584008806957020637650176911246520213936537600000000000000000000 : Int) = (607717246720753675541711918727876407575325887739014989761561832858850794934241893155301374813538175932396418880116016134311760777782911394899712863317193774161050624854748351021 : Int) * 8993907816826463788402383714759635289985807754176894951139226827700933101399976129163457443075331032104511437707966362880938188243607233595244361558992435942522880 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogP6) / ((1 : Rat) - (q11EdgeS003G013082F03LogY ^ 2))))) + ((q11EdgeS003G013082F03LogK : Rat) * L2.lo)) = N3.frac (607717246720753675541711918727876407575325887739014989761561832858850794934241893155301374813538175932396418880116016134311760777782911394899712863317193774161050624854748351021) (171545177780656123893783258719628053474155573924577616713318382791536962535857698996800564633852596895303944353255584008806957020637650176911246520213936537600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1148186891175116645212048897666145455379657271598222138099802161426484780498158604668631697423311363192274950362328290778695272638536766565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (23360799524224581268577620038336715038924175984875051821140848903119306756883054880944045306689171511959769968072639903586852436996382424922712627425954379071488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8993907816826463788402383714759635289985807754176894951139226827700933101399976129163457443075331032104511437707966362880938188243607233595244361558992435942522880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((88263049403809949063974289794978512895320389298870855273762034913747600873542436781230945360834163472438337188132433578767446754150391672 : Int) * 23360799524224581268577620038336715038924175984875051821140848903119306756883054880944045306689171511959769968072639903586852436996382424922712627425954379071488 + (18576008060193309331844343056018511645950845091965936453815400718133454560868722578818638810584727127621383572028442662667572161051164262366671 : Int) * 1148186891175116645212048897666145455379657271598222138099802161426484780498158604668631697423311363192274950362328290778695272638536766565) * (8993907816826463788402383714759635289985807754176894951139226827700933101399976129163457443075331032104511437707966362880938188243607233595244361558992435942522880 : Int) = (691376757626468220224341040176513061287436370910405057644862840557852000450270729823457955500334865004479914649640646797161157505322833487633955711558411030246479 : Int) * 1148186891175116645212048897666145455379657271598222138099802161426484780498158604668631697423311363192274950362328290778695272638536766565 * 23360799524224581268577620038336715038924175984875051821140848903119306756883054880944045306689171511959769968072639903586852436996382424922712627425954379071488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogP6) / ((1 : Rat) - (q11EdgeS003G013082F03LogY ^ 2))))) = N3.frac (691376757626468220224341040176513061287436370910405057644862840557852000450270729823457955500334865004479914649640646797161157505322833487633955711558411030246479) (8993907816826463788402383714759635289985807754176894951139226827700933101399976129163457443075331032104511437707966362880938188243607233595244361558992435942522880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (8993907816826463788402383714759635289985807754176894951139226827700933101399976129163457443075331032104511437707966362880938188243607233595244361558992435942522880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1187366442767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8993907816826463788402383714759635289985807754176894951139226827700933101399976129163457443075331032104511437707966362880938188243607233595244361558992435942522880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((691376757626468220224341040176513061287436370910405057644862840557852000450270729823457955500334865004479914649640646797161157505322833487633955711558411030246479 : Int) * 1187366442767 + (1 : Int) * 8993907816826463788402383714759635289985807754176894951139226827700933101399976129163457443075331032104511437707966362880938188243607233595244361558992435942522880) * (8993907816826463788402383714759635289985807754176894951139226827700933101399976129163457443075331032104511437707966362880938188243607233595244361558992435942522880 : Int) = (691376757634042889250583145008775694248402431132717488101494577494630515702592314218437278065873833668803124540870341371209756585223108026435597759594652322903119 : Int) * 8993907816826463788402383714759635289985807754176894951139226827700933101399976129163457443075331032104511437707966362880938188243607233595244361558992435942522880 * 1187366442767 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogP6) / ((1 : Rat) - (q11EdgeS003G013082F03LogY ^ 2))))) + ((q11EdgeS003G013082F03LogUp - q11EdgeS003G013082F03LogDown) / q11EdgeS003G013082F03LogDown)) = N3.frac (691376757634042889250583145008775694248402431132717488101494577494630515702592314218437278065873833668803124540870341371209756585223108026435597759594652322903119) (8993907816826463788402383714759635289985807754176894951139226827700933101399976129163457443075331032104511437707966362880938188243607233595244361558992435942522880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G013082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8993907816826463788402383714759635289985807754176894951139226827700933101399976129163457443075331032104511437707966362880938188243607233595244361558992435942522880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (171545177780656123893783258719628053474155573924577616713318382791536962535857698996800564633852596895303944353255584008806957020637650176911246520213936537600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((691376757634042889250583145008775694248402431132717488101494577494630515702592314218437278065873833668803124540870341371209756585223108026435597759594652322903119 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 8993907816826463788402383714759635289985807754176894951139226827700933101399976129163457443075331032104511437707966362880938188243607233595244361558992435942522880) * (171545177780656123893783258719628053474155573924577616713318382791536962535857698996800564633852596895303944353255584008806957020637650176911246520213936537600000000000000000000 : Int) = (607717246720898151161499856850916475961844788265640900983804407484274875963101532733095335383710585657595019291661697858918017391139329176867579703654007881731117683566657877459 : Int) * 8993907816826463788402383714759635289985807754176894951139226827700933101399976129163457443075331032104511437707966362880938188243607233595244361558992435942522880 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogP6) / ((1 : Rat) - (q11EdgeS003G013082F03LogY ^ 2))))) + ((q11EdgeS003G013082F03LogUp - q11EdgeS003G013082F03LogDown) / q11EdgeS003G013082F03LogDown)) + ((q11EdgeS003G013082F03LogK : Rat) * L2.hi)) = N3.frac (607717246720898151161499856850916475961844788265640900983804407484274875963101532733095335383710585657595019291661697858918017391139329176867579703654007881731117683566657877459) (171545177780656123893783258719628053474155573924577616713318382791536962535857698996800564633852596895303944353255584008806957020637650176911246520213936537600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (171545177780656123893783258719628053474155573924577616713318382791536962535857698996800564633852596895303944353255584008806957020637650176911246520213936537600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3895138224309 : Int) * 171545177780656123893783258719628053474155573924577616713318382791536962535857698996800564633852596895303944353255584008806957020637650176911246520213936537600000000000000000000 ≤ (607717246720753675541711918727876407575325887739014989761561832858850794934241893155301374813538175932396418880116016134311760777782911394899712863317193774161050624854748351021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168256003825001052864050986629343521802571398036658705114254421999663413012925384970859280924480866405796980262296751308582947158169553583025485774150088793986282993951541559296 rfl
  have hInt114 : (607717246720753675541711918727876407575325887739014989761561832858850794934241893155301374813538175932396418880116016134311760777782911394899712863317193774161050624854748351021 : Int) * 1099511627776 < ((3895138224309 : Int)+1) * 171545177780656123893783258719628053474155573924577616713318382791536962535857698996800564633852596895303944353255584008806957020637650176911246520213936537600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3289173955655071029732272090284531671584175887918911599063960791873549522932314025941283709371730489506964090958832700224009862468096593885760746063847743613717006048458440703 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogP6) / ((1 : Rat) - (q11EdgeS003G013082F03LogY ^ 2))))) + ((q11EdgeS003G013082F03LogK : Rat) * L2.lo))) = N3.frac (3895138224309) 1099511627776 := root129_rdn_cert (3895138224309 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (171545177780656123893783258719628053474155573924577616713318382791536962535857698996800564633852596895303944353255584008806957020637650176911246520213936537600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3895138224311 : Int)-1) * 171545177780656123893783258719628053474155573924577616713318382791536962535857698996800564633852596895303944353255584008806957020637650176911246520213936537600000000000000000000 < (607717246720898151161499856850916475961844788265640900983804407484274875963101532733095335383710585657595019291661697858918017391139329176867579703654007881731117683566657877459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155563449931327250564819489241469720548695101099280011930120845558509595685978655626286006208154252886069053114481328925255968445332633551258614766221347954194488245038228701183 rfl
  have hInt118 : (607717246720898151161499856850916475961844788265640900983804407484274875963101532733095335383710585657595019291661697858918017391139329176867579703654007881731117683566657877459 : Int) * 1099511627776 ≤ (3895138224311 : Int) * 171545177780656123893783258719628053474155573924577616713318382791536962535857698996800564633852596895303944353255584008806957020637650176911246520213936537600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15981727849328873328963769478158332925460472825297604783197537233027366849879043370514558425698344009234891238774255083550988575305016625652631753992588583405511754961771298816 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogP6) / ((1 : Rat) - (q11EdgeS003G013082F03LogY ^ 2))))) + ((q11EdgeS003G013082F03LogUp - q11EdgeS003G013082F03LogDown) / q11EdgeS003G013082F03LogDown)) + ((q11EdgeS003G013082F03LogK : Rat) * L2.hi))) = N3.frac (3895138224311) 1099511627776 := root129_rup_cert (3895138224311 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G013082F03LogPositive.lo = N3.frac (3895138224309) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G013082F03LogPositive.hi = N3.frac (3895138224311) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3895138224309 : Int) * 1099511627776 = (3895138224309 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogP6) / ((1 : Rat) - (q11EdgeS003G013082F03LogY ^ 2))))) + ((q11EdgeS003G013082F03LogK : Rat) * L2.lo))) = q11EdgeS003G013082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3895138224311 : Int) * 1099511627776 = (3895138224311 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082F03LogY * q11EdgeS003G013082F03LogP6) / ((1 : Rat) - (q11EdgeS003G013082F03LogY ^ 2))))) + ((q11EdgeS003G013082F03LogUp - q11EdgeS003G013082F03LogDown) / q11EdgeS003G013082F03LogDown)) + ((q11EdgeS003G013082F03LogK : Rat) * L2.hi))) = q11EdgeS003G013082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G013082F03LogValue : QI := ⟨((3895138224309 : Rat) / 1099511627776), ((3895138224311 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G013082F03LogValue_exact : logI q11EdgeS003G013082F03LogArgument = q11EdgeS003G013082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G013082F03LogArgument q11EdgeS003G013082F03LogK q11EdgeS003G013082F03LogPositive q11EdgeS003G013082F03LogValue q11EdgeS003G013082F03LogK_exact q11EdgeS003G013082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F03LogArgument = N3.frac (55446890128768735669595941975782529230114121) (1604509416404629581060776268527628025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1604509416404629581060776268527628025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1604509416404629581060776268527628024999999 rfl
  have hInt7 : (0 : Int) * 1604509416404629581060776268527628025000000 < (55446890128768735669595941975782529230114121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55446890128768735669595941975782529230114120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G013082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082F03LogPositive.lo = N3.frac (3895138224309) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G013082F03LogPositive.hi = N3.frac (3895138224311) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G013082F03LogValue.lo = N3.frac (3895138224309) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G013082F03LogValue.hi = N3.frac (3895138224311) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3895138224309 : Int) * 1099511627776 = (3895138224309 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G013082F03LogPositive.lo = q11EdgeS003G013082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3895138224311 : Int) * 1099511627776 = (3895138224311 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G013082F03LogPositive.hi = q11EdgeS003G013082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G013082F03AtanMagnitude : Rat := ((7438915910869306312989 : Rat) / 330787242475000000000)
def q11EdgeS003G013082F03AtanReduced : Rat := ((330787242475000000000 : Rat) / 7438915910869306312989)
def q11EdgeS003G013082F03AtanRatio : Rat := ((330787242475000000000 : Rat) / 7438915910869306312989)
def q11EdgeS003G013082F03AtanDown : Rat := ((24446063363 : Rat) / 549755813888)
def q11EdgeS003G013082F03AtanUp : Rat := ((48892126727 : Rat) / 1099511627776)
def q11EdgeS003G013082F03AtanIndex : Nat := 0
theorem q11EdgeS003G013082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G013082F03AtanArgument = q11EdgeS003G013082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G013082F03AtanArgument = N3.frac (7438915910869306312989) (330787242475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (0 : Int) * 330787242475000000000 ≤ (7438915910869306312989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7438915910869306312989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G013082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G013082F03AtanMagnitude = N3.frac (7438915910869306312989) (330787242475000000000) := rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7438915910869306312989 : Int) * 330787242475000000000 = (7438915910869306312989 : Int) * 330787242475000000000 := rfl
  have hBridge11 : q11EdgeS003G013082F03AtanArgument = q11EdgeS003G013082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G013082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G013082F03AtanMagnitude = q11EdgeS003G013082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G013082F03AtanMagnitude = N3.frac (7438915910869306312989) (330787242475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (1 : Int) * 330787242475000000000 < (7438915910869306312989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7108128668394306312988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G013082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7438915910869306312989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7438915910869306312989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 330787242475000000000 * (7438915910869306312989 : Int) = (330787242475000000000 : Int) * 1 * (7438915910869306312989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G013082F03AtanMagnitude) = N3.frac (330787242475000000000) (7438915910869306312989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G013082F03AtanReduced = N3.frac (330787242475000000000) (7438915910869306312989) := rfl
  have hInt14 : (7438915910869306312989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7438915910869306312989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (330787242475000000000 : Int) * 7438915910869306312989 = (330787242475000000000 : Int) * 7438915910869306312989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G013082F03AtanMagnitude) = q11EdgeS003G013082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G013082F03AtanIndex_exact : atIdx q11EdgeS003G013082F03AtanReduced = q11EdgeS003G013082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G013082F03AtanReduced = N3.frac (330787242475000000000) (7438915910869306312989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7438915910869306312989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7438915910869306312988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (330787242475000000000 : Int) * 8 < (1 : Int) * 7438915910869306312989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4792617971069306312988 rfl
  have hBridge13 : q11EdgeS003G013082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G013082F03AtanIndex]
theorem q11EdgeS003G013082F03AtanRatio_exact : (q11EdgeS003G013082F03AtanReduced - (q11EdgeS003G013082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G013082F03AtanReduced * ((q11EdgeS003G013082F03AtanIndex : Rat) / 4)) = q11EdgeS003G013082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G013082F03AtanReduced = N3.frac (330787242475000000000) (7438915910869306312989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G013082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G013082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G013082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G013082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7438915910869306312989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7438915910869306312989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((330787242475000000000 : Int) * 1 - (0 : Int) * 7438915910869306312989) * (7438915910869306312989 : Int) = (330787242475000000000 : Int) * 7438915910869306312989 * 1 := rfl
  have hBridge16 : (q11EdgeS003G013082F03AtanReduced - ((q11EdgeS003G013082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (330787242475000000000) (7438915910869306312989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7438915910869306312989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (330787242475000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7438915910869306312989 * 1 := rfl
  have hBridge22 : (q11EdgeS003G013082F03AtanReduced * ((q11EdgeS003G013082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G013082F03AtanReduced * ((q11EdgeS003G013082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7438915910869306312989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7438915910869306312989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (330787242475000000000 : Int) * 1 * (7438915910869306312989 : Int) = (330787242475000000000 : Int) * 7438915910869306312989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G013082F03AtanReduced - ((q11EdgeS003G013082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082F03AtanReduced * ((q11EdgeS003G013082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (330787242475000000000) (7438915910869306312989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G013082F03AtanRatio = N3.frac (330787242475000000000) (7438915910869306312989) := rfl
  have hInt35 : (7438915910869306312989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7438915910869306312989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (330787242475000000000 : Int) * 7438915910869306312989 = (330787242475000000000 : Int) * 7438915910869306312989 := rfl
  have hBridge38 : ((q11EdgeS003G013082F03AtanReduced - ((q11EdgeS003G013082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082F03AtanReduced * ((q11EdgeS003G013082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G013082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G013082F03AtanDown_exact : rdn q11EdgeS003G013082F03AtanRatio = q11EdgeS003G013082F03AtanDown := by
  have hBridge1 : q11EdgeS003G013082F03AtanRatio = N3.frac (330787242475000000000) (7438915910869306312989) := rfl
  have hInt2 : 0 < (7438915910869306312989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (48892126726 : Int) * 7438915910869306312989 ≤ (330787242475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2941811907229992155986 rfl
  have hInt4 : (330787242475000000000 : Int) * 1099511627776 < ((48892126726 : Int)+1) * 7438915910869306312989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4497104003639314157002 rfl
  have hBridge5 : (rdn q11EdgeS003G013082F03AtanRatio) = N3.frac (48892126726) 1099511627776 := root129_rdn_cert (48892126726 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082F03AtanDown = N3.frac (24446063363) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48892126726 : Int) * 549755813888 = (24446063363 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G013082F03AtanRatio) = q11EdgeS003G013082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G013082F03AtanUp_exact : rup q11EdgeS003G013082F03AtanRatio = q11EdgeS003G013082F03AtanUp := by
  have hBridge1 : q11EdgeS003G013082F03AtanRatio = N3.frac (330787242475000000000) (7438915910869306312989) := rfl
  have hInt2 : 0 < (7438915910869306312989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((48892126727 : Int)-1) * 7438915910869306312989 < (330787242475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2941811907229992155985 rfl
  have hInt4 : (330787242475000000000 : Int) * 1099511627776 ≤ (48892126727 : Int) * 7438915910869306312989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4497104003639314157003 rfl
  have hBridge5 : (rup q11EdgeS003G013082F03AtanRatio) = N3.frac (48892126727) 1099511627776 := root129_rup_cert (48892126727 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082F03AtanUp = N3.frac (48892126727) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48892126727 : Int) * 1099511627776 = (48892126727 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G013082F03AtanRatio) = q11EdgeS003G013082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G013082F03AtanH0 : Rat := ((8732036565682434278753680048720964788347984072355883403716706702714952606402057084557332676621968415068350021027389149197 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G013082F03AtanH1 : Rat := ((9625555622814213312805479829497683406106723200137273478291272162675739900524641872864887403372827 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G013082F03AtanH2 : Rat := ((19104661301872492814163382503343615154390737524130334419628622377735261437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G013082F03AtanH3 : Rat := ((9029156406775380341503811736774510685928265879535 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G013082F03AtanH4 : Rat := ((3319167513814699932614063 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G013082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082F03AtanP1 : Rat := ((597610013947810869769 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G013082F03AtanP2 : Rat := ((357137728770702702306732238846268278113361 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G013082F03AtanP3 : Rat := ((213429083071949137278146326683100056609887468442231675789883609 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G013082F03AtanP4 : Rat := ((127547357311496008724556077114718722880497063432969740507249273004788920537566716321 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G013082F03AtanP5 : Rat := ((76223577981929546493476524155549566270473436249791673992597279415466620561073131205925858608072297799849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G013082F03AtanP6 : Rat := ((45551973500932965789008451242654498765496364408400806657333042127219763784685518778901881312111091687352752550146265766864881 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G013082F03AtanH6_exact : hsum (-q11EdgeS003G013082F03AtanDown ^ 2) 6 0 = q11EdgeS003G013082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G013082F03AtanDown = N3.frac (24446063363) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24446063363 : Int) * (24446063363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597610013947810869769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F03AtanDown ^ 2) = (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) := pow_two q11EdgeS003G013082F03AtanDown
  have hBridge8 : (q11EdgeS003G013082F03AtanDown ^ 2) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F03AtanDown ^ 2)) = N3.frac (-597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G013082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G013082F03AtanH5_exact : hsum (-q11EdgeS003G013082F03AtanDown ^ 2) 5 1 = q11EdgeS003G013082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G013082F03AtanDown = N3.frac (24446063363) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24446063363 : Int) * (24446063363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597610013947810869769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F03AtanDown ^ 2) = (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) := pow_two q11EdgeS003G013082F03AtanDown
  have hBridge8 : (q11EdgeS003G013082F03AtanDown ^ 2) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F03AtanDown ^ 2)) = N3.frac (-597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-597610013947810869769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F03AtanDown ^ 2)) * q11EdgeS003G013082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082F03AtanDown ^ 2)) * q11EdgeS003G013082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082F03AtanDown ^ 2)) * q11EdgeS003G013082F03AtanH6)) = q11EdgeS003G013082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F03AtanDown ^ 2) 5 0 q11EdgeS003G013082F03AtanH6 q11EdgeS003G013082F03AtanH5 q11EdgeS003G013082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_506c7fd1e045685c : q11EdgeS003G013082F03AtanH4 = N3.frac (3319167513814699932614063) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G013082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F03AtanH4_exact : hsum (-q11EdgeS003G013082F03AtanDown ^ 2) 4 2 = q11EdgeS003G013082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G013082F03AtanDown = N3.frac (24446063363) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24446063363 : Int) * (24446063363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597610013947810869769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F03AtanDown ^ 2) = (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) := pow_two q11EdgeS003G013082F03AtanDown
  have hBridge8 : (q11EdgeS003G013082F03AtanDown ^ 2) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F03AtanDown ^ 2)) = N3.frac (-597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F03AtanH4 = N3.frac (3319167513814699932614063) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_506c7fd1e045685c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-597610013947810869769 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-597610013947810869769 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F03AtanDown ^ 2)) * q11EdgeS003G013082F03AtanH5) = N3.frac (-597610013947810869769) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-597610013947810869769 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319167513814699932614063 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082F03AtanDown ^ 2)) * q11EdgeS003G013082F03AtanH5)) = N3.frac (3319167513814699932614063) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319167513814699932614063 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319167513814699932614063 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082F03AtanDown ^ 2)) * q11EdgeS003G013082F03AtanH5)) = q11EdgeS003G013082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F03AtanDown ^ 2) 4 1 q11EdgeS003G013082F03AtanH5 q11EdgeS003G013082F03AtanH4 q11EdgeS003G013082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4611c43c83fa715e : q11EdgeS003G013082F03AtanH3 = N3.frac (9029156406775380341503811736774510685928265879535) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G013082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F03AtanH3_exact : hsum (-q11EdgeS003G013082F03AtanDown ^ 2) 3 3 = q11EdgeS003G013082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G013082F03AtanDown = N3.frac (24446063363) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24446063363 : Int) * (24446063363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597610013947810869769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F03AtanDown ^ 2) = (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) := pow_two q11EdgeS003G013082F03AtanDown
  have hBridge8 : (q11EdgeS003G013082F03AtanDown ^ 2) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F03AtanDown ^ 2)) = N3.frac (-597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F03AtanH3 = N3.frac (9029156406775380341503811736774510685928265879535) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4611c43c83fa715e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F03AtanH4 = N3.frac (3319167513814699932614063) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_506c7fd1e045685c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-597610013947810869769 : Int) * (3319167513814699932614063 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1983567744225923554498309379641499741830961447 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F03AtanDown ^ 2)) * q11EdgeS003G013082F03AtanH4) = N3.frac (-1983567744225923554498309379641499741830961447) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1983567744225923554498309379641499741830961447 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9029156406775380341503811736774510685928265879535 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082F03AtanDown ^ 2)) * q11EdgeS003G013082F03AtanH4)) = N3.frac (9029156406775380341503811736774510685928265879535) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9029156406775380341503811736774510685928265879535 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9029156406775380341503811736774510685928265879535 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082F03AtanDown ^ 2)) * q11EdgeS003G013082F03AtanH4)) = q11EdgeS003G013082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F03AtanDown ^ 2) 3 2 q11EdgeS003G013082F03AtanH4 q11EdgeS003G013082F03AtanH3 q11EdgeS003G013082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3cda1a50289ed6ba : q11EdgeS003G013082F03AtanH2 = N3.frac (19104661301872492814163382503343615154390737524130334419628622377735261437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G013082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F03AtanH2_exact : hsum (-q11EdgeS003G013082F03AtanDown ^ 2) 2 4 = q11EdgeS003G013082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G013082F03AtanDown = N3.frac (24446063363) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24446063363 : Int) * (24446063363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597610013947810869769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F03AtanDown ^ 2) = (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) := pow_two q11EdgeS003G013082F03AtanDown
  have hBridge8 : (q11EdgeS003G013082F03AtanDown ^ 2) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F03AtanDown ^ 2)) = N3.frac (-597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F03AtanH2 = N3.frac (19104661301872492814163382503343615154390737524130334419628622377735261437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3cda1a50289ed6ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F03AtanH3 = N3.frac (9029156406775380341503811736774510685928265879535) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4611c43c83fa715e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-597610013947810869769 : Int) * (9029156406775380341503811736774510685928265879535 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-5395914286190000921152149377659879960747309345195422256378954127277415 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F03AtanDown ^ 2)) * q11EdgeS003G013082F03AtanH3) = N3.frac (-5395914286190000921152149377659879960747309345195422256378954127277415) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-5395914286190000921152149377659879960747309345195422256378954127277415 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19104661301872492814163382503343615154390737524130334419628622377735261437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082F03AtanDown ^ 2)) * q11EdgeS003G013082F03AtanH3)) = N3.frac (19104661301872492814163382503343615154390737524130334419628622377735261437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19104661301872492814163382503343615154390737524130334419628622377735261437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19104661301872492814163382503343615154390737524130334419628622377735261437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082F03AtanDown ^ 2)) * q11EdgeS003G013082F03AtanH3)) = q11EdgeS003G013082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F03AtanDown ^ 2) 2 3 q11EdgeS003G013082F03AtanH3 q11EdgeS003G013082F03AtanH2 q11EdgeS003G013082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c119abf4496e5051 : q11EdgeS003G013082F03AtanH1 = N3.frac (9625555622814213312805479829497683406106723200137273478291272162675739900524641872864887403372827) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G013082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F03AtanH1_exact : hsum (-q11EdgeS003G013082F03AtanDown ^ 2) 1 5 = q11EdgeS003G013082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G013082F03AtanDown = N3.frac (24446063363) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24446063363 : Int) * (24446063363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597610013947810869769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F03AtanDown ^ 2) = (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) := pow_two q11EdgeS003G013082F03AtanDown
  have hBridge8 : (q11EdgeS003G013082F03AtanDown ^ 2) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F03AtanDown ^ 2)) = N3.frac (-597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F03AtanH1 = N3.frac (9625555622814213312805479829497683406106723200137273478291272162675739900524641872864887403372827) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c119abf4496e5051
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F03AtanH2 = N3.frac (19104661301872492814163382503343615154390737524130334419628622377735261437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3cda1a50289ed6ba
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-597610013947810869769 : Int) * (19104661301872492814163382503343615154390737524130334419628622377735261437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-11417136907080223000184508884475548448447594089031011118231966365915502899732483684023574798053 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F03AtanDown ^ 2)) * q11EdgeS003G013082F03AtanH2) = N3.frac (-11417136907080223000184508884475548448447594089031011118231966365915502899732483684023574798053) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-11417136907080223000184508884475548448447594089031011118231966365915502899732483684023574798053 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9625555622814213312805479829497683406106723200137273478291272162675739900524641872864887403372827 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082F03AtanDown ^ 2)) * q11EdgeS003G013082F03AtanH2)) = N3.frac (9625555622814213312805479829497683406106723200137273478291272162675739900524641872864887403372827) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9625555622814213312805479829497683406106723200137273478291272162675739900524641872864887403372827 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9625555622814213312805479829497683406106723200137273478291272162675739900524641872864887403372827 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082F03AtanDown ^ 2)) * q11EdgeS003G013082F03AtanH2)) = q11EdgeS003G013082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F03AtanDown ^ 2) 1 4 q11EdgeS003G013082F03AtanH2 q11EdgeS003G013082F03AtanH1 q11EdgeS003G013082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_86ec3a4ade4b698b : q11EdgeS003G013082F03AtanH0 = N3.frac (8732036565682434278753680048720964788347984072355883403716706702714952606402057084557332676621968415068350021027389149197) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G013082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F03AtanH0_exact : hsum (-q11EdgeS003G013082F03AtanDown ^ 2) 0 6 = q11EdgeS003G013082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G013082F03AtanDown = N3.frac (24446063363) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24446063363 : Int) * (24446063363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597610013947810869769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F03AtanDown ^ 2) = (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) := pow_two q11EdgeS003G013082F03AtanDown
  have hBridge8 : (q11EdgeS003G013082F03AtanDown ^ 2) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F03AtanDown ^ 2)) = N3.frac (-597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F03AtanH0 = N3.frac (8732036565682434278753680048720964788347984072355883403716706702714952606402057084557332676621968415068350021027389149197) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_86ec3a4ade4b698b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F03AtanH1 = N3.frac (9625555622814213312805479829497683406106723200137273478291272162675739900524641872864887403372827) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c119abf4496e5051
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-597610013947810869769 : Int) * (9625555622814213312805479829497683406106723200137273478291272162675739900524641872864887403372827 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-5752328430005431361319883886883009066498908262534049367506842610578653645164340629895008061310477436927802103050366963 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F03AtanDown ^ 2)) * q11EdgeS003G013082F03AtanH1) = N3.frac (-5752328430005431361319883886883009066498908262534049367506842610578653645164340629895008061310477436927802103050366963) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-5752328430005431361319883886883009066498908262534049367506842610578653645164340629895008061310477436927802103050366963 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8732036565682434278753680048720964788347984072355883403716706702714952606402057084557332676621968415068350021027389149197 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082F03AtanDown ^ 2)) * q11EdgeS003G013082F03AtanH1)) = N3.frac (8732036565682434278753680048720964788347984072355883403716706702714952606402057084557332676621968415068350021027389149197) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8732036565682434278753680048720964788347984072355883403716706702714952606402057084557332676621968415068350021027389149197 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8732036565682434278753680048720964788347984072355883403716706702714952606402057084557332676621968415068350021027389149197 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082F03AtanDown ^ 2)) * q11EdgeS003G013082F03AtanH1)) = q11EdgeS003G013082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F03AtanDown ^ 2) 0 5 q11EdgeS003G013082F03AtanH1 q11EdgeS003G013082F03AtanH0 q11EdgeS003G013082F03AtanH1_exact hBridge33
theorem q11EdgeS003G013082F03AtanP0_exact : (q11EdgeS003G013082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G013082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G013082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0e190dc0a809e1c5 : q11EdgeS003G013082F03AtanP1 = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G013082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F03AtanP1_exact : (q11EdgeS003G013082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G013082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G013082F03AtanP1 = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0e190dc0a809e1c5
  have hBridge2 : q11EdgeS003G013082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082F03AtanDown = N3.frac (24446063363) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24446063363 : Int) * (24446063363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597610013947810869769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F03AtanDown ^ 2) = (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) := pow_two q11EdgeS003G013082F03AtanDown
  have hBridge10 : (q11EdgeS003G013082F03AtanDown ^ 2) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (597610013947810869769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597610013947810869769 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F03AtanP0 * (q11EdgeS003G013082F03AtanDown ^ 2)) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (597610013947810869769 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (597610013947810869769 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F03AtanP0 * (q11EdgeS003G013082F03AtanDown ^ 2)) = q11EdgeS003G013082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F03AtanDown ^ 2) 0 q11EdgeS003G013082F03AtanP0 q11EdgeS003G013082F03AtanP1 q11EdgeS003G013082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_49d149777eb9e5ec : q11EdgeS003G013082F03AtanP2 = N3.frac (357137728770702702306732238846268278113361) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G013082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F03AtanP2_exact : (q11EdgeS003G013082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G013082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G013082F03AtanP2 = N3.frac (357137728770702702306732238846268278113361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_49d149777eb9e5ec
  have hBridge2 : q11EdgeS003G013082F03AtanP1 = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0e190dc0a809e1c5
  have hBridge3 : q11EdgeS003G013082F03AtanDown = N3.frac (24446063363) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24446063363 : Int) * (24446063363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597610013947810869769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F03AtanDown ^ 2) = (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) := pow_two q11EdgeS003G013082F03AtanDown
  have hBridge10 : (q11EdgeS003G013082F03AtanDown ^ 2) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (597610013947810869769 : Int) * (597610013947810869769 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (357137728770702702306732238846268278113361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F03AtanP1 * (q11EdgeS003G013082F03AtanDown ^ 2)) = N3.frac (357137728770702702306732238846268278113361) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (357137728770702702306732238846268278113361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (357137728770702702306732238846268278113361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F03AtanP1 * (q11EdgeS003G013082F03AtanDown ^ 2)) = q11EdgeS003G013082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F03AtanDown ^ 2) 1 q11EdgeS003G013082F03AtanP1 q11EdgeS003G013082F03AtanP2 q11EdgeS003G013082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_72bfc8b1b5faade7 : q11EdgeS003G013082F03AtanP3 = N3.frac (213429083071949137278146326683100056609887468442231675789883609) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G013082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F03AtanP3_exact : (q11EdgeS003G013082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G013082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G013082F03AtanP3 = N3.frac (213429083071949137278146326683100056609887468442231675789883609) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_72bfc8b1b5faade7
  have hBridge2 : q11EdgeS003G013082F03AtanP2 = N3.frac (357137728770702702306732238846268278113361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_49d149777eb9e5ec
  have hBridge3 : q11EdgeS003G013082F03AtanDown = N3.frac (24446063363) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24446063363 : Int) * (24446063363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597610013947810869769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F03AtanDown ^ 2) = (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) := pow_two q11EdgeS003G013082F03AtanDown
  have hBridge10 : (q11EdgeS003G013082F03AtanDown ^ 2) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (357137728770702702306732238846268278113361 : Int) * (597610013947810869769 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (213429083071949137278146326683100056609887468442231675789883609 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F03AtanP2 * (q11EdgeS003G013082F03AtanDown ^ 2)) = N3.frac (213429083071949137278146326683100056609887468442231675789883609) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (213429083071949137278146326683100056609887468442231675789883609 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (213429083071949137278146326683100056609887468442231675789883609 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F03AtanP2 * (q11EdgeS003G013082F03AtanDown ^ 2)) = q11EdgeS003G013082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F03AtanDown ^ 2) 2 q11EdgeS003G013082F03AtanP2 q11EdgeS003G013082F03AtanP3 q11EdgeS003G013082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5403a594005023c8 : q11EdgeS003G013082F03AtanP4 = N3.frac (127547357311496008724556077114718722880497063432969740507249273004788920537566716321) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G013082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F03AtanP4_exact : (q11EdgeS003G013082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G013082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G013082F03AtanP4 = N3.frac (127547357311496008724556077114718722880497063432969740507249273004788920537566716321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5403a594005023c8
  have hBridge2 : q11EdgeS003G013082F03AtanP3 = N3.frac (213429083071949137278146326683100056609887468442231675789883609) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_72bfc8b1b5faade7
  have hBridge3 : q11EdgeS003G013082F03AtanDown = N3.frac (24446063363) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24446063363 : Int) * (24446063363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597610013947810869769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F03AtanDown ^ 2) = (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) := pow_two q11EdgeS003G013082F03AtanDown
  have hBridge10 : (q11EdgeS003G013082F03AtanDown ^ 2) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (213429083071949137278146326683100056609887468442231675789883609 : Int) * (597610013947810869769 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (127547357311496008724556077114718722880497063432969740507249273004788920537566716321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F03AtanP3 * (q11EdgeS003G013082F03AtanDown ^ 2)) = N3.frac (127547357311496008724556077114718722880497063432969740507249273004788920537566716321) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127547357311496008724556077114718722880497063432969740507249273004788920537566716321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (127547357311496008724556077114718722880497063432969740507249273004788920537566716321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F03AtanP3 * (q11EdgeS003G013082F03AtanDown ^ 2)) = q11EdgeS003G013082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F03AtanDown ^ 2) 3 q11EdgeS003G013082F03AtanP3 q11EdgeS003G013082F03AtanP4 q11EdgeS003G013082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_38cc074a83efce53 : q11EdgeS003G013082F03AtanP5 = N3.frac (76223577981929546493476524155549566270473436249791673992597279415466620561073131205925858608072297799849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G013082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F03AtanP5_exact : (q11EdgeS003G013082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G013082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G013082F03AtanP5 = N3.frac (76223577981929546493476524155549566270473436249791673992597279415466620561073131205925858608072297799849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_38cc074a83efce53
  have hBridge2 : q11EdgeS003G013082F03AtanP4 = N3.frac (127547357311496008724556077114718722880497063432969740507249273004788920537566716321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5403a594005023c8
  have hBridge3 : q11EdgeS003G013082F03AtanDown = N3.frac (24446063363) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24446063363 : Int) * (24446063363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597610013947810869769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F03AtanDown ^ 2) = (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) := pow_two q11EdgeS003G013082F03AtanDown
  have hBridge10 : (q11EdgeS003G013082F03AtanDown ^ 2) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127547357311496008724556077114718722880497063432969740507249273004788920537566716321 : Int) * (597610013947810869769 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (76223577981929546493476524155549566270473436249791673992597279415466620561073131205925858608072297799849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F03AtanP4 * (q11EdgeS003G013082F03AtanDown ^ 2)) = N3.frac (76223577981929546493476524155549566270473436249791673992597279415466620561073131205925858608072297799849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76223577981929546493476524155549566270473436249791673992597279415466620561073131205925858608072297799849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (76223577981929546493476524155549566270473436249791673992597279415466620561073131205925858608072297799849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F03AtanP4 * (q11EdgeS003G013082F03AtanDown ^ 2)) = q11EdgeS003G013082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F03AtanDown ^ 2) 4 q11EdgeS003G013082F03AtanP4 q11EdgeS003G013082F03AtanP5 q11EdgeS003G013082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_45f0dd31fa56759b : q11EdgeS003G013082F03AtanP6 = N3.frac (45551973500932965789008451242654498765496364408400806657333042127219763784685518778901881312111091687352752550146265766864881) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G013082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F03AtanP6_exact : (q11EdgeS003G013082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G013082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G013082F03AtanP6 = N3.frac (45551973500932965789008451242654498765496364408400806657333042127219763784685518778901881312111091687352752550146265766864881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_45f0dd31fa56759b
  have hBridge2 : q11EdgeS003G013082F03AtanP5 = N3.frac (76223577981929546493476524155549566270473436249791673992597279415466620561073131205925858608072297799849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_38cc074a83efce53
  have hBridge3 : q11EdgeS003G013082F03AtanDown = N3.frac (24446063363) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24446063363 : Int) * (24446063363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597610013947810869769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F03AtanDown ^ 2) = (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanDown) := pow_two q11EdgeS003G013082F03AtanDown
  have hBridge10 : (q11EdgeS003G013082F03AtanDown ^ 2) = N3.frac (597610013947810869769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76223577981929546493476524155549566270473436249791673992597279415466620561073131205925858608072297799849 : Int) * (597610013947810869769 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (45551973500932965789008451242654498765496364408400806657333042127219763784685518778901881312111091687352752550146265766864881 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F03AtanP5 * (q11EdgeS003G013082F03AtanDown ^ 2)) = N3.frac (45551973500932965789008451242654498765496364408400806657333042127219763784685518778901881312111091687352752550146265766864881) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45551973500932965789008451242654498765496364408400806657333042127219763784685518778901881312111091687352752550146265766864881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (45551973500932965789008451242654498765496364408400806657333042127219763784685518778901881312111091687352752550146265766864881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F03AtanP5 * (q11EdgeS003G013082F03AtanDown ^ 2)) = q11EdgeS003G013082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F03AtanDown ^ 2) 5 q11EdgeS003G013082F03AtanP5 q11EdgeS003G013082F03AtanP6 q11EdgeS003G013082F03AtanP5_exact hBridge19
def q11EdgeS003G013082F03AtanSeries : QI := ⟨((838701641193046123209429608597873931370269596282336128702419881311339693710314625543515452905181472097261802368055224940681220406142383152985875759272357397 : Rat) / (45045 * 2 ^ 507)), ((838701641210211556152151010882457214136175905098184837674561149426497593792132272596351395315730608407624567757348559051185613658381140064834056857330323947 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G013082F03AtanShifted : QI := ⟨((838701641193046123209429608597873931370269596282336128702419881311339693710314625543515452905181472097261802368055224940681220406142383152985875759272357397 : Rat) / (45045 * 2 ^ 507)), ((838701641210211556152151010882457214136175905098184837674561149426497593792132272596351395315730608407624567757348559051185613658381140064834056857330323947 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G013082F03AtanPositive : QI := ⟨((549466243194946756634011246352868133749647104201024649742542271208085105201039997916081699709703926114946780577085559879186778681375044671178031373506485072262968011038721 : Rat) / (859165191650390625 * 2 ^ 507)), ((549466243195274161286360514797720954670746624921463648907344143429690867802603900909196281092461880104322497401177249177362130306657625250686978813531204069631891149774847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G013082F03AtanValue : QI := ⟨((419562221623 : Rat) / 274877906944), ((839124443247 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e8678c7845f27b38 : q11EdgeS003G013082F03AtanSeries.lo = N3.frac (838701641193046123209429608597873931370269596282336128702419881311339693710314625543515452905181472097261802368055224940681220406142383152985875759272357397) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c0873c7b421d84f9 : q11EdgeS003G013082F03AtanSeries.hi = N3.frac (838701641210211556152151010882457214136175905098184837674561149426497593792132272596351395315730608407624567757348559051185613658381140064834056857330323947) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F03AtanSeries_exact : atser q11EdgeS003G013082F03AtanRatio = q11EdgeS003G013082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G013082F03AtanRatio q11EdgeS003G013082F03AtanDown q11EdgeS003G013082F03AtanUp q11EdgeS003G013082F03AtanH0 q11EdgeS003G013082F03AtanP6 q11EdgeS003G013082F03AtanSeries
    q11EdgeS003G013082F03AtanDown_exact q11EdgeS003G013082F03AtanUp_exact q11EdgeS003G013082F03AtanH0_exact q11EdgeS003G013082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F03AtanDown = N3.frac (24446063363) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G013082F03AtanUp = N3.frac (48892126727) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G013082F03AtanH0 = N3.frac (8732036565682434278753680048720964788347984072355883403716706702714952606402057084557332676621968415068350021027389149197) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_86ec3a4ade4b698b
  have hBridge7 : q11EdgeS003G013082F03AtanP6 = N3.frac (45551973500932965789008451242654498765496364408400806657333042127219763784685518778901881312111091687352752550146265766864881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_45f0dd31fa56759b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (24446063363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24446063363 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G013082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (24446063363 : Int) * (8732036565682434278753680048720964788347984072355883403716706702714952606402057084557332676621968415068350021027389149197 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (213463919172705699714495667140461632322446702726126702373098721756256535543646686942631603418971028672545568589897937499728522569511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanH0) = N3.frac (213463919172705699714495667140461632322446702726126702373098721756256535543646686942631603418971028672545568589897937499728522569511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24446063363 : Int) * (45551973500932965789008451242654498765496364408400806657333042127219763784685518778901881312111091687352752550146265766864881 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1113566430513504221293611888020427965138329402473904129045475776435562652506314881097561778115773326684127974573335447854616666785454803 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanP6) = N3.frac (1113566430513504221293611888020427965138329402473904129045475776435562652506314881097561778115773326684127974573335447854616666785454803) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1113566430513504221293611888020427965138329402473904129045475776435562652506314881097561778115773326684127974573335447854616666785454803 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1113566430513504221293611888020427965138329402473904129045475776435562652506314881097561778115773326684127974573335447854616666785454803 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanP6) / (13 : Rat)) = N3.frac (1113566430513504221293611888020427965138329402473904129045475776435562652506314881097561778115773326684127974573335447854616666785454803) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((213463919172705699714495667140461632322446702726126702373098721756256535543646686942631603418971028672545568589897937499728522569511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1113566430513504221293611888020427965138329402473904129045475776435562652506314881097561778115773326684127974573335447854616666785454803 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (838701641193046123209429608597873931370269596282336128702419881311339693710314625543515452905181472097261802368055224940681220406142383152985875759272357397 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanH0) - ((q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanP6) / (13 : Rat))) = N3.frac (838701641193046123209429608597873931370269596282336128702419881311339693710314625543515452905181472097261802368055224940681220406142383152985875759272357397) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((213463919172705699714495667140461632322446702726126702373098721756256535543646686942631603418971028672545568589897937499728522569511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1113566430513504221293611888020427965138329402473904129045475776435562652506314881097561778115773326684127974573335447854616666785454803 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (838701641193046130926444972056458184934999980263901927111042640455495307995461756241964634773943598103364924710364378861688084199357036785479376582474142187 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanH0) + ((q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanP6) / (13 : Rat))) = N3.frac (838701641193046130926444972056458184934999980263901927111042640455495307995461756241964634773943598103364924710364378861688084199357036785479376582474142187) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((48892126727 : Int) * 549755813888 - (24446063363 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G013082F03AtanUp - q11EdgeS003G013082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((838701641193046130926444972056458184934999980263901927111042640455495307995461756241964634773943598103364924710364378861688084199357036785479376582474142187 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (838701641210211556152151010882457214136175905098184837674561149426497593792132272596351395315730608407624567757348559051185613658381140064834056857330323947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanH0) + ((q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G013082F03AtanUp - q11EdgeS003G013082F03AtanDown)) = N3.frac (838701641210211556152151010882457214136175905098184837674561149426497593792132272596351395315730608407624567757348559051185613658381140064834056857330323947) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G013082F03AtanSeries.lo = N3.frac (838701641193046123209429608597873931370269596282336128702419881311339693710314625543515452905181472097261802368055224940681220406142383152985875759272357397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8678c7845f27b38
  have hBridge52 : q11EdgeS003G013082F03AtanSeries.hi = N3.frac (838701641210211556152151010882457214136175905098184837674561149426497593792132272596351395315730608407624567757348559051185613658381140064834056857330323947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0873c7b421d84f9
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (838701641193046123209429608597873931370269596282336128702419881311339693710314625543515452905181472097261802368055224940681220406142383152985875759272357397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (838701641193046123209429608597873931370269596282336128702419881311339693710314625543515452905181472097261802368055224940681220406142383152985875759272357397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanH0) - ((q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanP6) / (13 : Rat))) = q11EdgeS003G013082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (838701641210211556152151010882457214136175905098184837674561149426497593792132272596351395315730608407624567757348559051185613658381140064834056857330323947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (838701641210211556152151010882457214136175905098184837674561149426497593792132272596351395315730608407624567757348559051185613658381140064834056857330323947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanH0) + ((q11EdgeS003G013082F03AtanDown * q11EdgeS003G013082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G013082F03AtanUp - q11EdgeS003G013082F03AtanDown)) = q11EdgeS003G013082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4b77e9c3a2db9b66 : q11EdgeS003G013082F03AtanShifted.lo = N3.frac (838701641193046123209429608597873931370269596282336128702419881311339693710314625543515452905181472097261802368055224940681220406142383152985875759272357397) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_20dec55e14f8a1f8 : q11EdgeS003G013082F03AtanShifted.hi = N3.frac (838701641210211556152151010882457214136175905098184837674561149426497593792132272596351395315730608407624567757348559051185613658381140064834056857330323947) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F03AtanShifted_exact : atanS q11EdgeS003G013082F03AtanReduced = q11EdgeS003G013082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G013082F03AtanReduced q11EdgeS003G013082F03AtanRatio q11EdgeS003G013082F03AtanIndex q11EdgeS003G013082F03AtanSeries q11EdgeS003G013082F03AtanShifted
    q11EdgeS003G013082F03AtanIndex_exact q11EdgeS003G013082F03AtanRatio_exact q11EdgeS003G013082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F03AtanSeries.lo = N3.frac (838701641193046123209429608597873931370269596282336128702419881311339693710314625543515452905181472097261802368055224940681220406142383152985875759272357397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8678c7845f27b38
  have hBridge5 : q11EdgeS003G013082F03AtanSeries.hi = N3.frac (838701641210211556152151010882457214136175905098184837674561149426497593792132272596351395315730608407624567757348559051185613658381140064834056857330323947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0873c7b421d84f9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (838701641193046123209429608597873931370269596282336128702419881311339693710314625543515452905181472097261802368055224940681220406142383152985875759272357397 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (838701641193046123209429608597873931370269596282336128702419881311339693710314625543515452905181472097261802368055224940681220406142383152985875759272357397 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G013082F03AtanSeries.lo) = N3.frac (838701641193046123209429608597873931370269596282336128702419881311339693710314625543515452905181472097261802368055224940681220406142383152985875759272357397) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (838701641210211556152151010882457214136175905098184837674561149426497593792132272596351395315730608407624567757348559051185613658381140064834056857330323947 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (838701641210211556152151010882457214136175905098184837674561149426497593792132272596351395315730608407624567757348559051185613658381140064834056857330323947 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G013082F03AtanSeries.hi) = N3.frac (838701641210211556152151010882457214136175905098184837674561149426497593792132272596351395315730608407624567757348559051185613658381140064834056857330323947) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G013082F03AtanShifted.lo = N3.frac (838701641193046123209429608597873931370269596282336128702419881311339693710314625543515452905181472097261802368055224940681220406142383152985875759272357397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b77e9c3a2db9b66
  have hBridge17 : q11EdgeS003G013082F03AtanShifted.hi = N3.frac (838701641210211556152151010882457214136175905098184837674561149426497593792132272596351395315730608407624567757348559051185613658381140064834056857330323947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_20dec55e14f8a1f8
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (838701641193046123209429608597873931370269596282336128702419881311339693710314625543515452905181472097261802368055224940681220406142383152985875759272357397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (838701641193046123209429608597873931370269596282336128702419881311339693710314625543515452905181472097261802368055224940681220406142383152985875759272357397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G013082F03AtanSeries.lo) = q11EdgeS003G013082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (838701641210211556152151010882457214136175905098184837674561149426497593792132272596351395315730608407624567757348559051185613658381140064834056857330323947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (838701641210211556152151010882457214136175905098184837674561149426497593792132272596351395315730608407624567757348559051185613658381140064834056857330323947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G013082F03AtanSeries.hi) = q11EdgeS003G013082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G013082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a69f43ddc3cf0fcd : q11EdgeS003G013082F03AtanPositive.lo = N3.frac (549466243194946756634011246352868133749647104201024649742542271208085105201039997916081699709703926114946780577085559879186778681375044671178031373506485072262968011038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de1b9411035bb143 : q11EdgeS003G013082F03AtanPositive.hi = N3.frac (549466243195274161286360514797720954670746624921463648907344143429690867802603900909196281092461880104322497401177249177362130306657625250686978813531204069631891149774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F03AtanPositive_exact : atanP q11EdgeS003G013082F03AtanMagnitude = q11EdgeS003G013082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G013082F03AtanMagnitude q11EdgeS003G013082F03AtanReduced q11EdgeS003G013082F03AtanShifted q11EdgeS003G013082F03AtanPositive
    q11EdgeS003G013082F03AtanReduced_exact q11EdgeS003G013082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F03AtanMagnitude = N3.frac (7438915910869306312989) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (1 : Int) * 330787242475000000000 < (7438915910869306312989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7108128668394306312988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G013082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G013082F03AtanShifted.lo = N3.frac (838701641193046123209429608597873931370269596282336128702419881311339693710314625543515452905181472097261802368055224940681220406142383152985875759272357397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b77e9c3a2db9b66
  have hBridge24 : q11EdgeS003G013082F03AtanShifted.hi = N3.frac (838701641210211556152151010882457214136175905098184837674561149426497593792132272596351395315730608407624567757348559051185613658381140064834056857330323947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_20dec55e14f8a1f8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (838701641210211556152151010882457214136175905098184837674561149426497593792132272596351395315730608407624567757348559051185613658381140064834056857330323947 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (549466243194946756634011246352868133749647104201024649742542271208085105201039997916081699709703926114946780577085559879186778681375044671178031373506485072262968011038721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082F03AtanShifted.hi) = N3.frac (549466243194946756634011246352868133749647104201024649742542271208085105201039997916081699709703926114946780577085559879186778681375044671178031373506485072262968011038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (838701641193046123209429608597873931370269596282336128702419881311339693710314625543515452905181472097261802368055224940681220406142383152985875759272357397 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (549466243195274161286360514797720954670746624921463648907344143429690867802603900909196281092461880104322497401177249177362130306657625250686978813531204069631891149774847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082F03AtanShifted.lo) = N3.frac (549466243195274161286360514797720954670746624921463648907344143429690867802603900909196281092461880104322497401177249177362130306657625250686978813531204069631891149774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G013082F03AtanPositive.lo = N3.frac (549466243194946756634011246352868133749647104201024649742542271208085105201039997916081699709703926114946780577085559879186778681375044671178031373506485072262968011038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a69f43ddc3cf0fcd
  have hBridge46 : q11EdgeS003G013082F03AtanPositive.hi = N3.frac (549466243195274161286360514797720954670746624921463648907344143429690867802603900909196281092461880104322497401177249177362130306657625250686978813531204069631891149774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de1b9411035bb143
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (549466243194946756634011246352868133749647104201024649742542271208085105201039997916081699709703926114946780577085559879186778681375044671178031373506485072262968011038721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (549466243194946756634011246352868133749647104201024649742542271208085105201039997916081699709703926114946780577085559879186778681375044671178031373506485072262968011038721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082F03AtanShifted.hi) = q11EdgeS003G013082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (549466243195274161286360514797720954670746624921463648907344143429690867802603900909196281092461880104322497401177249177362130306657625250686978813531204069631891149774847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (549466243195274161286360514797720954670746624921463648907344143429690867802603900909196281092461880104322497401177249177362130306657625250686978813531204069631891149774847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082F03AtanShifted.lo) = q11EdgeS003G013082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G013082F03AtanValue_exact : atanI q11EdgeS003G013082F03AtanArgument = q11EdgeS003G013082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G013082F03AtanArgument q11EdgeS003G013082F03AtanMagnitude q11EdgeS003G013082F03AtanPositive q11EdgeS003G013082F03AtanValue
    q11EdgeS003G013082F03AtanMagnitude_exact q11EdgeS003G013082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F03AtanArgument = N3.frac (7438915910869306312989) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (0 : Int) * 330787242475000000000 ≤ (7438915910869306312989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7438915910869306312989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G013082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082F03AtanPositive.lo = N3.frac (549466243194946756634011246352868133749647104201024649742542271208085105201039997916081699709703926114946780577085559879186778681375044671178031373506485072262968011038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a69f43ddc3cf0fcd
  have hBridge10 : q11EdgeS003G013082F03AtanPositive.hi = N3.frac (549466243195274161286360514797720954670746624921463648907344143429690867802603900909196281092461880104322497401177249177362130306657625250686978813531204069631891149774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de1b9411035bb143
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1678248886492 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (549466243194946756634011246352868133749647104201024649742542271208085105201039997916081699709703926114946780577085559879186778681375044671178031373506485072262968011038721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 343452259928173685008282693925104594817787902403047551463035676824011097643607157094988034934965854665473454542460028228010685501438209295091365559102545742201263275114496 rfl
  have hInt13 : (549466243194946756634011246352868133749647104201024649742542271208085105201039997916081699709703926114946780577085559879186778681375044671178031373506485072262968011038721 : Int) * 1099511627776 < ((1678248886492 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16532798501225022351932466947940336362872842137992129792518179806580569492741879342309087401021334687216219985191200772502476903614055182660547344372654257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G013082F03AtanPositive.lo) = N3.frac (1678248886492) 1099511627776 := root129_rdn_cert (1678248886492 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1678248886494 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (549466243195274161286360514797720954670746624921463648907344143429690867802603900909196281092461880104322497401177249177362130306657625250686978813531204069631891149774847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 343452423744754507930984752755621354660451362865618881117591254780770933750430016894713803668786080616666132925228691423114892050154135355346371129722687210190240871350271 rfl
  have hInt17 : (549466243195274161286360514797720954670746624921463648907344143429690867802603900909196281092461880104322497401177249177362130306657625250686978813531204069631891149774847 : Int) * 1099511627776 ≤ (1678248886494 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16532634684644199429230408117423576520209381675420800137962601849820733385919019542583318667201108736023541602422537577398270354898129122405541773752512789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G013082F03AtanPositive.hi) = N3.frac (1678248886494) 1099511627776 := root129_rup_cert (1678248886494 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G013082F03AtanValue.lo = N3.frac (419562221623) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G013082F03AtanValue.hi = N3.frac (839124443247) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1678248886492 : Int) * 274877906944 = (419562221623 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G013082F03AtanPositive.lo) = q11EdgeS003G013082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1678248886494 : Int) * 549755813888 = (839124443247 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G013082F03AtanPositive.hi) = q11EdgeS003G013082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G013082F03 : EV := ⟨⟨((5418657367315 : Rat) / 1099511627776), ((5418657367323 : Rat) / 1099511627776)⟩, ⟨((3895138224309 : Rat) / 2199023255552), ((3895138224311 : Rat) / 2199023255552)⟩, ⟨((419562221623 : Rat) / 274877906944), ((839124443247 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G013082F03AtU_exact : edge q11EdgeS003G013082F03U q11EdgeS003G013082Y = q11EdgeS003G013082F03 := by
  refine q11Edge082_exact q11EdgeS003G013082F03U q11EdgeS003G013082Y q11EdgeS003G013082F03LogArgument q11EdgeS003G013082F03AtanArgument q11EdgeS003G013082F03LogValue q11EdgeS003G013082F03AtanValue q11EdgeS003G013082F03
    q11EdgeS003G013082F03LogArgument_exact q11EdgeS003G013082F03AtanArgument_exact q11EdgeS003G013082F03LogValue_exact q11EdgeS003G013082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F03U = N3.frac (7438915910869306312989) (1266692313233418805000) := rfl
  have hBridge5 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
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
  have hInt17 : 0 < (1266692313233418805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1266692313233418804999 rfl
  have hInt18 : (0 : Int) * 1266692313233418805000 ≤ (7438915910869306312989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7438915910869306312989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G013082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (253338462646683761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253338462646683760 rfl
  have hInt22 : (0 : Int) * 253338462646683761 ≤ (66157448495000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66157448495000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G013082F03LogValue.lo = N3.frac (3895138224309) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G013082F03LogValue.hi = N3.frac (3895138224311) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3895138224309 : Int) * (2199023255552 : Int) = (3895138224309 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F03LogValue.lo) = N3.frac (3895138224309) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3895138224311 : Int) * (2199023255552 : Int) = (3895138224311 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F03LogValue.hi) = N3.frac (3895138224311) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G013082F03AtanValue.lo = N3.frac (419562221623) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G013082F03AtanValue.hi = N3.frac (839124443247) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3895138224309 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1696114968757 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F03LogValue.lo) - (1 : Rat)) = N3.frac (1696114968757) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7438915910869306312989 : Int) * (1696114968757 : Int) * (2785485854429246352254157455360000 : Int) = (12617256627750043673765600598284673 : Int) * 1266692313233418805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F03LogValue.lo) - (1 : Rat))) = N3.frac (12617256627750043673765600598284673) (2785485854429246352254157455360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1088080411886424356349280256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (66157448495000000 : Int) * (419562221623 : Int) * (1088080411886424356349280256 : Int) = (433705719804240590740390625 : Int) * 253338462646683761 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G013082Y * q11EdgeS003G013082F03AtanValue.lo) = N3.frac (433705719804240590740390625) (1088080411886424356349280256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1088080411886424356349280256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12617256627750043673765600598284673 : Int) * 1088080411886424356349280256 + (433705719804240590740390625 : Int) * 2785485854429246352254157455360000) * (2785485854429246352254157455360000 : Int) = (13727543270448899586061000598284673 : Int) * 2785485854429246352254157455360000 * 1088080411886424356349280256 := rfl
  have hBridge57 : ((q11EdgeS003G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F03AtanValue.lo)) = N3.frac (13727543270448899586061000598284673) (2785485854429246352254157455360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3895138224311 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1696114968759 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F03LogValue.hi) - (1 : Rat)) = N3.frac (1696114968759) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7438915910869306312989 : Int) * (1696114968759 : Int) * (2785485854429246352254157455360000 : Int) = (12617256627764921505587339210910651 : Int) * 1266692313233418805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F03LogValue.hi) - (1 : Rat))) = N3.frac (12617256627764921505587339210910651) (2785485854429246352254157455360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2176160823772848712698560512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (66157448495000000 : Int) * (839124443247 : Int) * (2176160823772848712698560512 : Int) = (867411439609514891613515625 : Int) * 253338462646683761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G013082Y * q11EdgeS003G013082F03AtanValue.hi) = N3.frac (867411439609514891613515625) (2176160823772848712698560512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2176160823772848712698560512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12617256627764921505587339210910651 : Int) * 2176160823772848712698560512 + (867411439609514891613515625 : Int) * 2785485854429246352254157455360000) * (2785485854429246352254157455360000 : Int) = (13727543270465100566852639210910651 : Int) * 2785485854429246352254157455360000 * 2176160823772848712698560512 := rfl
  have hBridge77 : ((q11EdgeS003G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F03AtanValue.hi)) = N3.frac (13727543270465100566852639210910651) (2785485854429246352254157455360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2785485854429246352254157455360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5418657367315 : Int) * 2785485854429246352254157455360000 ≤ (13727543270448899586061000598284673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1990811052823415026793448103477248 rfl
  have hInt80 : (13727543270448899586061000598284673 : Int) * 1099511627776 < ((5418657367315 : Int)+1) * 2785485854429246352254157455360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794674801605831325460709351882751 rfl
  have hBridge81 : (rdn ((q11EdgeS003G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F03AtanValue.lo))) = N3.frac (5418657367315) 1099511627776 := root129_rdn_cert (5418657367315 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2785485854429246352254157455360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5418657367323 : Int)-1) * 2785485854429246352254157455360000 < (13727543270465100566852639210910651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305576833600970619737722559922175 rfl
  have hInt84 : (13727543270465100566852639210910651 : Int) * 1099511627776 ≤ (5418657367323 : Int) * 2785485854429246352254157455360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2479909020828275732516434895437824 rfl
  have hBridge85 : (rup ((q11EdgeS003G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F03AtanValue.hi))) = N3.frac (5418657367323) 1099511627776 := root129_rup_cert (5418657367323 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G013082F03.g.lo = N3.frac (5418657367315) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5418657367315 : Int) * 1099511627776 = (5418657367315 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F03AtanValue.lo))) = q11EdgeS003G013082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G013082F03.g.hi = N3.frac (5418657367323) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5418657367323 : Int) * 1099511627776 = (5418657367323 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F03AtanValue.hi))) = q11EdgeS003G013082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G013082F03.l.lo = N3.frac (3895138224309) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3895138224309 : Int) * 2199023255552 = (3895138224309 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F03LogValue.lo) = q11EdgeS003G013082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G013082F03.l.hi = N3.frac (3895138224311) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3895138224311 : Int) * 2199023255552 = (3895138224311 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F03LogValue.hi) = q11EdgeS003G013082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G013082F03.a.lo = N3.frac (419562221623) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (419562221623 : Int) * 274877906944 = (419562221623 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G013082F03AtanValue.lo = q11EdgeS003G013082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G013082F03.a.hi = N3.frac (839124443247) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (839124443247 : Int) * 549755813888 = (839124443247 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G013082F03AtanValue.hi = q11EdgeS003G013082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G013082F03_exact : edge (q11EdgeS003G013082X + frequencyEdge 3) q11EdgeS003G013082Y = q11EdgeS003G013082F03 := by
  rw [q11EdgeS003G013082F03U_exact]
  exact q11EdgeS003G013082F03AtU_exact

end Li2Lean.P0.Q11Data
end
