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
def q11EdgeS003G013082F04U : Rat := ((8705608224102725117989 : Rat) / 1266692313233418805000)
def q11EdgeS003G013082F04LogArgument : Rat := ((75897034751349217884088994932937853971404121 : Rat) / 1604509416404629581060776268527628025000000)
def q11EdgeS003G013082F04AtanArgument : Rat := ((8705608224102725117989 : Rat) / 330787242475000000000)
theorem q11EdgeS003G013082F04U_exact : q11EdgeS003G013082X + frequencyEdge 4 = q11EdgeS003G013082F04U := by
  have hBridge1 : q11EdgeS003G013082X = N3.frac (3005492814552340495489) (1266692313233418805000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3005492814552340495489 : Int) * 2 + (9 : Int) * 1266692313233418805000) * (1266692313233418805000 : Int) = (8705608224102725117989 : Int) * 1266692313233418805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G013082X + frequencyEdge 4) = N3.frac (8705608224102725117989) (1266692313233418805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G013082F04U = N3.frac (8705608224102725117989) (1266692313233418805000) := rfl
  have hInt9 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8705608224102725117989 : Int) * 1266692313233418805000 = (8705608224102725117989 : Int) * 1266692313233418805000 := rfl
  have hBridge12 : (q11EdgeS003G013082X + frequencyEdge 4) = q11EdgeS003G013082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G013082F04LogArgument_exact : q11EdgeS003G013082F04U ^ 2 + q11EdgeS003G013082Y ^ 2 = q11EdgeS003G013082F04LogArgument := by
  have hBridge1 : q11EdgeS003G013082F04U = N3.frac (8705608224102725117989) (1266692313233418805000) := rfl
  have hInt2 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8705608224102725117989 : Int) * (8705608224102725117989 : Int) * (1604509416404629581060776268527628025000000 : Int) = (75787614551565003439963369932937853971404121 : Int) * 1266692313233418805000 * 1266692313233418805000 := rfl
  have hBridge6 : (q11EdgeS003G013082F04U * q11EdgeS003G013082F04U) = N3.frac (75787614551565003439963369932937853971404121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F04U ^ 2) = (q11EdgeS003G013082F04U * q11EdgeS003G013082F04U) := pow_two q11EdgeS003G013082F04U
  have hBridge8 : (q11EdgeS003G013082F04U ^ 2) = N3.frac (75787614551565003439963369932937853971404121) (1604509416404629581060776268527628025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((75787614551565003439963369932937853971404121 : Int) * 64180376656185183242431050741105121 + (4376807991368577765025000000000000 : Int) * 1604509416404629581060776268527628025000000) * (1604509416404629581060776268527628025000000 : Int) = (75897034751349217884088994932937853971404121 : Int) * 1604509416404629581060776268527628025000000 * 64180376656185183242431050741105121 := rfl
  have hBridge21 : ((q11EdgeS003G013082F04U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = N3.frac (75897034751349217884088994932937853971404121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G013082F04LogArgument = N3.frac (75897034751349217884088994932937853971404121) (1604509416404629581060776268527628025000000) := rfl
  have hInt23 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75897034751349217884088994932937853971404121 : Int) * 1604509416404629581060776268527628025000000 = (75897034751349217884088994932937853971404121 : Int) * 1604509416404629581060776268527628025000000 := rfl
  have hBridge26 : ((q11EdgeS003G013082F04U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = q11EdgeS003G013082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G013082F04AtanArgument_exact : q11EdgeS003G013082F04U / q11EdgeS003G013082Y = q11EdgeS003G013082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G013082F04U = N3.frac (8705608224102725117989) (1266692313233418805000) := rfl
  have hBridge2 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (66157448495000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8705608224102725117989 : Int) * 253338462646683761 * (330787242475000000000 : Int) = (8705608224102725117989 : Int) * 1266692313233418805000 * (66157448495000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G013082F04U / q11EdgeS003G013082Y) = N3.frac (8705608224102725117989) (330787242475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G013082F04AtanArgument = N3.frac (8705608224102725117989) (330787242475000000000) := rfl
  have hInt10 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8705608224102725117989 : Int) * 330787242475000000000 = (8705608224102725117989 : Int) * 330787242475000000000 := rfl
  have hBridge13 : (q11EdgeS003G013082F04U / q11EdgeS003G013082Y) = q11EdgeS003G013082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G013082F04LogK : Int := 6
def q11EdgeS003G013082F04LogDown : Rat := ((812647850583 : Rat) / 1099511627776)
def q11EdgeS003G013082F04LogUp : Rat := ((101580981323 : Rat) / 137438953472)
def q11EdgeS003G013082F04LogY : Rat := ((-286863777193 : Rat) / 1912159478359)
theorem q11EdgeS003G013082F04LogK_exact : logRed q11EdgeS003G013082F04LogArgument = q11EdgeS003G013082F04LogK := by
  have hBridge1 : q11EdgeS003G013082F04LogArgument = N3.frac (75897034751349217884088994932937853971404121) (1604509416404629581060776268527628025000000) := rfl
  have hInt2 : (1604509416404629581060776268527628025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-505207691061880884096280198545620056797719 : Int) * 75897034751349217884088994932937853971404121 + (23897501188302678816036179720973422172017972 : Int) * 1604509416404629581060776268527628025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G013082F04LogArgument.num = (75897034751349217884088994932937853971404121 : Int) ∧ q11EdgeS003G013082F04LogArgument.den = (1604509416404629581060776268527628025000000 : Nat) := N3.canonical hInt2 (-505207691061880884096280198545620056797719) (23897501188302678816036179720973422172017972) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 75897034751349217884088994932937853971404121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (75897034751349217884088994932937853971404121 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 75897034751349217884088994932937853971404121 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (75897034751349217884088994932937853971404121 : Int) * 1 * (51344301324948146593944840592884096800000000 : Int) = (75897034751349217884088994932937853971404121 : Int) * 1604509416404629581060776268527628025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G013082F04LogArgument / pow2z (5 : Int)) = N3.frac (75897034751349217884088994932937853971404121) (51344301324948146593944840592884096800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (51344301324948146593944840592884096800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51344301324948146593944840592884096799999999 rfl
  have hInt41 : (4 : Int) * 51344301324948146593944840592884096800000000 < (75897034751349217884088994932937853971404121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22313898954255067276487622427277174714212362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G013082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G013082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G013082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 75897034751349217884088994932937853971404121 : Int) - (Nat.log2 1604509416404629581060776268527628025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G013082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G013082F04LogDown_exact : rdn (q11EdgeS003G013082F04LogArgument / pow2z q11EdgeS003G013082F04LogK) = q11EdgeS003G013082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G013082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G013082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F04LogArgument = N3.frac (75897034751349217884088994932937853971404121) (1604509416404629581060776268527628025000000) := rfl
  have hInt10 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102688602649896293187889681185768193600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75897034751349217884088994932937853971404121 : Int) * 1 * (102688602649896293187889681185768193600000000 : Int) = (75897034751349217884088994932937853971404121 : Int) * 1604509416404629581060776268527628025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F04LogArgument / pow2z q11EdgeS003G013082F04LogK) = N3.frac (75897034751349217884088994932937853971404121) (102688602649896293187889681185768193600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102688602649896293187889681185768193600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (812647850583 : Int) * 102688602649896293187889681185768193600000000 ≤ (75897034751349217884088994932937853971404121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17637240961446928222658519220114368224464896 rfl
  have hInt18 : (75897034751349217884088994932937853971404121 : Int) * 1099511627776 < ((812647850583 : Int)+1) * 102688602649896293187889681185768193600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85051361688449364965231161965653825375535103 rfl
  have hBridge19 : (rdn (q11EdgeS003G013082F04LogArgument / pow2z q11EdgeS003G013082F04LogK)) = N3.frac (812647850583) 1099511627776 := root129_rdn_cert (812647850583 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082F04LogDown = N3.frac (812647850583) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (812647850583 : Int) * 1099511627776 = (812647850583 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G013082F04LogArgument / pow2z q11EdgeS003G013082F04LogK)) = q11EdgeS003G013082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082F04LogUp_exact : rup (q11EdgeS003G013082F04LogArgument / pow2z q11EdgeS003G013082F04LogK) = q11EdgeS003G013082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G013082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G013082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F04LogArgument = N3.frac (75897034751349217884088994932937853971404121) (1604509416404629581060776268527628025000000) := rfl
  have hInt10 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102688602649896293187889681185768193600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75897034751349217884088994932937853971404121 : Int) * 1 * (102688602649896293187889681185768193600000000 : Int) = (75897034751349217884088994932937853971404121 : Int) * 1604509416404629581060776268527628025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F04LogArgument / pow2z q11EdgeS003G013082F04LogK) = N3.frac (75897034751349217884088994932937853971404121) (102688602649896293187889681185768193600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102688602649896293187889681185768193600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((812647850584 : Int)-1) * 102688602649896293187889681185768193600000000 < (75897034751349217884088994932937853971404121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17637240961446928222658519220114368224464895 rfl
  have hInt18 : (75897034751349217884088994932937853971404121 : Int) * 1099511627776 ≤ (812647850584 : Int) * 102688602649896293187889681185768193600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85051361688449364965231161965653825375535104 rfl
  have hBridge19 : (rup (q11EdgeS003G013082F04LogArgument / pow2z q11EdgeS003G013082F04LogK)) = N3.frac (812647850584) 1099511627776 := root129_rup_cert (812647850584 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082F04LogUp = N3.frac (101580981323) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (812647850584 : Int) * 137438953472 = (101580981323 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G013082F04LogArgument / pow2z q11EdgeS003G013082F04LogK)) = q11EdgeS003G013082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082F04LogY_exact : logCoordinate q11EdgeS003G013082F04LogDown = q11EdgeS003G013082F04LogY := by
  have hBridge1 : q11EdgeS003G013082F04LogDown = N3.frac (812647850583) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((812647850583 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-286863777193 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G013082F04LogDown - (1 : Rat)) = N3.frac (-286863777193) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((812647850583 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1912159478359 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G013082F04LogDown + (1 : Rat)) = N3.frac (1912159478359) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-286863777193 : Int) * 1099511627776 * (1912159478359 : Int) = (-286863777193 : Int) * 1099511627776 * (1912159478359 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G013082F04LogDown - (1 : Rat)) / (q11EdgeS003G013082F04LogDown + (1 : Rat))) = N3.frac (-286863777193) (1912159478359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G013082F04LogDown = ((q11EdgeS003G013082F04LogDown - (1 : Rat)) / (q11EdgeS003G013082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G013082F04LogDown = N3.frac (-286863777193) (1912159478359) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G013082F04LogY = N3.frac (-286863777193) (1912159478359) := rfl
  have hInt23 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-286863777193 : Int) * 1912159478359 = (-286863777193 : Int) * 1912159478359 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G013082F04LogDown = q11EdgeS003G013082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G013082F04LogH0 : Rat := ((325939233181347113212053708878506971376365539959836501686919969327177576296876694705036672773804883058813735838879213438248564 : Rat) / 323479158533630167516448000187106014530006276021886343735922747145215610002654222486052389315675181210362262235245170214558495)
def q11EdgeS003G013082F04LogH1 : Rat := ((29894883152878301785919111478361561782407439511896422448107443094334490434361323863272278756190434181 : Rat) / 88470418885804618188479270234660744189930075445923640012401630623386793767764068721782478162679230895)
def q11EdgeS003G013082F04LogH2 : Rat := ((4918452525969920514936515729291029881585305439014196853823503768287763194784 : Rat) / 24196350248067085742251938712991438728636082649074152987940239253192281151295)
def q11EdgeS003G013082F04LogH3 : Rat := ((1347118158744511121384934208278794338964999559838415 : Rat) / 9264664073942866956584448946152795543412445437791573)
def q11EdgeS003G013082F04LogH4 : Rat := ((40960510017448709205294932 : Rat) / 361979033197138135943955219)
def q11EdgeS003G013082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082F04LogP1 : Rat := ((82290826665435146959249 : Rat) / 3656353870678162989332881)
def q11EdgeS003G013082F04LogP2 : Rat := ((6771780153280692228219911908025313650866644001 : Rat) / 13368923627623184641536001365299849268993427760161)
def q11EdgeS003G013082F04LogP3 : Rat := ((557255386810055294786060212679572229090577189511847197615636537315249 : Rat) / 48881515652660779277276643864629169148759762927422531288768160107459153841)
def q11EdgeS003G013082F04LogP4 : Rat := ((45857006444366275529400680083331419915980496176789103187568748308553526162582899124469288001 : Rat) / 178728118961221450885816707544769180181676920092775030328084102269468270237907209538954501338745921)
def q11EdgeS003G013082F04LogP5 : Rat := ((3773610968709087682276070258153965655691894177711187758642738898014618392443260039472087155160155061709523191671249 : Rat) / 653493249562889227305955555933547504101022779842194633809944943727708303035665095931418968314495315576489418657060949928401)
def q11EdgeS003G013082F04LogP6 : Rat := ((310533566128824348610889123082925143659097519026699164518387592901075574319473372072341375356998150938440203880322558091615974404807932001 : Rat) / 2389402572501320770273867659259079245636500564203520931671749264646700792896694569252572682070750383567169479750142844524347413192474864223705053281)
theorem q11EdgeS003G013082F04LogH6_exact : hsum (q11EdgeS003G013082F04LogY ^ 2) 6 0 = q11EdgeS003G013082F04LogH6 := by
  have hBridge1 : q11EdgeS003G013082F04LogY = N3.frac (-286863777193) (1912159478359) := rfl
  have hInt2 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-286863777193 : Int) * (-286863777193 : Int) * (3656353870678162989332881 : Int) = (82290826665435146959249 : Int) * 1912159478359 * 1912159478359 := rfl
  have hBridge6 : (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) = N3.frac (82290826665435146959249) (3656353870678162989332881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F04LogY ^ 2) = (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) := pow_two q11EdgeS003G013082F04LogY
  have hBridge8 : (q11EdgeS003G013082F04LogY ^ 2) = N3.frac (82290826665435146959249) (3656353870678162989332881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G013082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G013082F04LogH5_exact : hsum (q11EdgeS003G013082F04LogY ^ 2) 5 1 = q11EdgeS003G013082F04LogH5 := by
  have hBridge1 : q11EdgeS003G013082F04LogY = N3.frac (-286863777193) (1912159478359) := rfl
  have hInt2 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-286863777193 : Int) * (-286863777193 : Int) * (3656353870678162989332881 : Int) = (82290826665435146959249 : Int) * 1912159478359 * 1912159478359 := rfl
  have hBridge6 : (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) = N3.frac (82290826665435146959249) (3656353870678162989332881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F04LogY ^ 2) = (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) := pow_two q11EdgeS003G013082F04LogY
  have hBridge8 : (q11EdgeS003G013082F04LogY ^ 2) = N3.frac (82290826665435146959249) (3656353870678162989332881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82290826665435146959249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3656353870678162989332881 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G013082F04LogY ^ 2) * q11EdgeS003G013082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082F04LogY ^ 2) * q11EdgeS003G013082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082F04LogY ^ 2) * q11EdgeS003G013082F04LogH6)) = q11EdgeS003G013082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F04LogY ^ 2) 5 0 q11EdgeS003G013082F04LogH6 q11EdgeS003G013082F04LogH5 q11EdgeS003G013082F04LogH6_exact hBridge32
theorem q11EdgeS003G013082F04LogH4_exact : hsum (q11EdgeS003G013082F04LogY ^ 2) 4 2 = q11EdgeS003G013082F04LogH4 := by
  have hBridge1 : q11EdgeS003G013082F04LogY = N3.frac (-286863777193) (1912159478359) := rfl
  have hInt2 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-286863777193 : Int) * (-286863777193 : Int) * (3656353870678162989332881 : Int) = (82290826665435146959249 : Int) * 1912159478359 * 1912159478359 := rfl
  have hBridge6 : (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) = N3.frac (82290826665435146959249) (3656353870678162989332881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F04LogY ^ 2) = (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) := pow_two q11EdgeS003G013082F04LogY
  have hBridge8 : (q11EdgeS003G013082F04LogY ^ 2) = N3.frac (82290826665435146959249) (3656353870678162989332881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F04LogH4 = N3.frac (40960510017448709205294932) (361979033197138135943955219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40219892577459792882661691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82290826665435146959249 : Int) * (1 : Int) * (40219892577459792882661691 : Int) = (82290826665435146959249 : Int) * 3656353870678162989332881 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G013082F04LogY ^ 2) * q11EdgeS003G013082F04LogH5) = N3.frac (82290826665435146959249) (40219892577459792882661691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40219892577459792882661691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (361979033197138135943955219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40219892577459792882661691 + (82290826665435146959249 : Int) * 9) * (361979033197138135943955219 : Int) = (40960510017448709205294932 : Int) * 9 * 40219892577459792882661691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082F04LogY ^ 2) * q11EdgeS003G013082F04LogH5)) = N3.frac (40960510017448709205294932) (361979033197138135943955219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (361979033197138135943955219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (361979033197138135943955219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40960510017448709205294932 : Int) * 361979033197138135943955219 = (40960510017448709205294932 : Int) * 361979033197138135943955219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082F04LogY ^ 2) * q11EdgeS003G013082F04LogH5)) = q11EdgeS003G013082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F04LogY ^ 2) 4 1 q11EdgeS003G013082F04LogH5 q11EdgeS003G013082F04LogH4 q11EdgeS003G013082F04LogH5_exact hBridge32
theorem q11EdgeS003G013082F04LogH3_exact : hsum (q11EdgeS003G013082F04LogY ^ 2) 3 3 = q11EdgeS003G013082F04LogH3 := by
  have hBridge1 : q11EdgeS003G013082F04LogY = N3.frac (-286863777193) (1912159478359) := rfl
  have hInt2 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-286863777193 : Int) * (-286863777193 : Int) * (3656353870678162989332881 : Int) = (82290826665435146959249 : Int) * 1912159478359 * 1912159478359 := rfl
  have hBridge6 : (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) = N3.frac (82290826665435146959249) (3656353870678162989332881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F04LogY ^ 2) = (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) := pow_two q11EdgeS003G013082F04LogY
  have hBridge8 : (q11EdgeS003G013082F04LogY ^ 2) = N3.frac (82290826665435146959249) (3656353870678162989332881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F04LogH3 = N3.frac (1347118158744511121384934208278794338964999559838415) (9264664073942866956584448946152795543412445437791573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F04LogH4 = N3.frac (40960510017448709205294932) (361979033197138135943955219) := rfl
  have hInt19 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (361979033197138135943955219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1323523439134695279512064135164685077630349348255939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82290826665435146959249 : Int) * (40960510017448709205294932 : Int) * (1323523439134695279512064135164685077630349348255939 : Int) = (3370674229973691696124296159158465904950030226068 : Int) * 3656353870678162989332881 * 361979033197138135943955219 := rfl
  have hBridge23 : ((q11EdgeS003G013082F04LogY ^ 2) * q11EdgeS003G013082F04LogH4) = N3.frac (3370674229973691696124296159158465904950030226068) (1323523439134695279512064135164685077630349348255939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1323523439134695279512064135164685077630349348255939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9264664073942866956584448946152795543412445437791573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1323523439134695279512064135164685077630349348255939 + (3370674229973691696124296159158465904950030226068 : Int) * 7) * (9264664073942866956584448946152795543412445437791573 : Int) = (1347118158744511121384934208278794338964999559838415 : Int) * 7 * 1323523439134695279512064135164685077630349348255939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082F04LogY ^ 2) * q11EdgeS003G013082F04LogH4)) = N3.frac (1347118158744511121384934208278794338964999559838415) (9264664073942866956584448946152795543412445437791573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9264664073942866956584448946152795543412445437791573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9264664073942866956584448946152795543412445437791573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1347118158744511121384934208278794338964999559838415 : Int) * 9264664073942866956584448946152795543412445437791573 = (1347118158744511121384934208278794338964999559838415 : Int) * 9264664073942866956584448946152795543412445437791573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082F04LogY ^ 2) * q11EdgeS003G013082F04LogH4)) = q11EdgeS003G013082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F04LogY ^ 2) 3 2 q11EdgeS003G013082F04LogH4 q11EdgeS003G013082F04LogH3 q11EdgeS003G013082F04LogH4_exact hBridge32
theorem q11EdgeS003G013082F04LogH2_exact : hsum (q11EdgeS003G013082F04LogY ^ 2) 2 4 = q11EdgeS003G013082F04LogH2 := by
  have hBridge1 : q11EdgeS003G013082F04LogY = N3.frac (-286863777193) (1912159478359) := rfl
  have hInt2 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-286863777193 : Int) * (-286863777193 : Int) * (3656353870678162989332881 : Int) = (82290826665435146959249 : Int) * 1912159478359 * 1912159478359 := rfl
  have hBridge6 : (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) = N3.frac (82290826665435146959249) (3656353870678162989332881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F04LogY ^ 2) = (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) := pow_two q11EdgeS003G013082F04LogY
  have hBridge8 : (q11EdgeS003G013082F04LogY ^ 2) = N3.frac (82290826665435146959249) (3656353870678162989332881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F04LogH2 = N3.frac (4918452525969920514936515729291029881585305439014196853823503768287763194784) (24196350248067085742251938712991438728636082649074152987940239253192281151295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F04LogH3 = N3.frac (1347118158744511121384934208278794338964999559838415) (9264664073942866956584448946152795543412445437791573) := rfl
  have hInt19 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9264664073942866956584448946152795543412445437791573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4839270049613417148450387742598287745727216529814830597588047850638456230259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82290826665435146959249 : Int) * (1347118158744511121384934208278794338964999559838415 : Int) * (4839270049613417148450387742598287745727216529814830597588047850638456230259 : Int) = (15836495271300673297225597338548427171617781839873251247091183529861392905 : Int) * 3656353870678162989332881 * 9264664073942866956584448946152795543412445437791573 := rfl
  have hBridge23 : ((q11EdgeS003G013082F04LogY ^ 2) * q11EdgeS003G013082F04LogH3) = N3.frac (15836495271300673297225597338548427171617781839873251247091183529861392905) (4839270049613417148450387742598287745727216529814830597588047850638456230259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4839270049613417148450387742598287745727216529814830597588047850638456230259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24196350248067085742251938712991438728636082649074152987940239253192281151295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4839270049613417148450387742598287745727216529814830597588047850638456230259 + (15836495271300673297225597338548427171617781839873251247091183529861392905 : Int) * 5) * (24196350248067085742251938712991438728636082649074152987940239253192281151295 : Int) = (4918452525969920514936515729291029881585305439014196853823503768287763194784 : Int) * 5 * 4839270049613417148450387742598287745727216529814830597588047850638456230259 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082F04LogY ^ 2) * q11EdgeS003G013082F04LogH3)) = N3.frac (4918452525969920514936515729291029881585305439014196853823503768287763194784) (24196350248067085742251938712991438728636082649074152987940239253192281151295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24196350248067085742251938712991438728636082649074152987940239253192281151295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24196350248067085742251938712991438728636082649074152987940239253192281151295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4918452525969920514936515729291029881585305439014196853823503768287763194784 : Int) * 24196350248067085742251938712991438728636082649074152987940239253192281151295 = (4918452525969920514936515729291029881585305439014196853823503768287763194784 : Int) * 24196350248067085742251938712991438728636082649074152987940239253192281151295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082F04LogY ^ 2) * q11EdgeS003G013082F04LogH3)) = q11EdgeS003G013082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F04LogY ^ 2) 2 3 q11EdgeS003G013082F04LogH3 q11EdgeS003G013082F04LogH2 q11EdgeS003G013082F04LogH3_exact hBridge32
theorem q11EdgeS003G013082F04LogH1_exact : hsum (q11EdgeS003G013082F04LogY ^ 2) 1 5 = q11EdgeS003G013082F04LogH1 := by
  have hBridge1 : q11EdgeS003G013082F04LogY = N3.frac (-286863777193) (1912159478359) := rfl
  have hInt2 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-286863777193 : Int) * (-286863777193 : Int) * (3656353870678162989332881 : Int) = (82290826665435146959249 : Int) * 1912159478359 * 1912159478359 := rfl
  have hBridge6 : (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) = N3.frac (82290826665435146959249) (3656353870678162989332881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F04LogY ^ 2) = (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) := pow_two q11EdgeS003G013082F04LogY
  have hBridge8 : (q11EdgeS003G013082F04LogY ^ 2) = N3.frac (82290826665435146959249) (3656353870678162989332881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F04LogH1 = N3.frac (29894883152878301785919111478361561782407439511896422448107443094334490434361323863272278756190434181) (88470418885804618188479270234660744189930075445923640012401630623386793767764068721782478162679230895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F04LogH2 = N3.frac (4918452525969920514936515729291029881585305439014196853823503768287763194784) (24196350248067085742251938712991438728636082649074152987940239253192281151295) := rfl
  have hInt19 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24196350248067085742251938712991438728636082649074152987940239253192281151295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88470418885804618188479270234660744189930075445923640012401630623386793767764068721782478162679230895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82290826665435146959249 : Int) * (4918452525969920514936515729291029881585305439014196853823503768287763194784 : Int) * (88470418885804618188479270234660744189930075445923640012401630623386793767764068721782478162679230895 : Int) = (404743524276762389759354733474647052430747696588542443973566219872225845106634289344786035297357216 : Int) * 3656353870678162989332881 * 24196350248067085742251938712991438728636082649074152987940239253192281151295 := rfl
  have hBridge23 : ((q11EdgeS003G013082F04LogY ^ 2) * q11EdgeS003G013082F04LogH2) = N3.frac (404743524276762389759354733474647052430747696588542443973566219872225845106634289344786035297357216) (88470418885804618188479270234660744189930075445923640012401630623386793767764068721782478162679230895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88470418885804618188479270234660744189930075445923640012401630623386793767764068721782478162679230895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88470418885804618188479270234660744189930075445923640012401630623386793767764068721782478162679230895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88470418885804618188479270234660744189930075445923640012401630623386793767764068721782478162679230895 + (404743524276762389759354733474647052430747696588542443973566219872225845106634289344786035297357216 : Int) * 3) * (88470418885804618188479270234660744189930075445923640012401630623386793767764068721782478162679230895 : Int) = (29894883152878301785919111478361561782407439511896422448107443094334490434361323863272278756190434181 : Int) * 3 * 88470418885804618188479270234660744189930075445923640012401630623386793767764068721782478162679230895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082F04LogY ^ 2) * q11EdgeS003G013082F04LogH2)) = N3.frac (29894883152878301785919111478361561782407439511896422448107443094334490434361323863272278756190434181) (88470418885804618188479270234660744189930075445923640012401630623386793767764068721782478162679230895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88470418885804618188479270234660744189930075445923640012401630623386793767764068721782478162679230895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88470418885804618188479270234660744189930075445923640012401630623386793767764068721782478162679230895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29894883152878301785919111478361561782407439511896422448107443094334490434361323863272278756190434181 : Int) * 88470418885804618188479270234660744189930075445923640012401630623386793767764068721782478162679230895 = (29894883152878301785919111478361561782407439511896422448107443094334490434361323863272278756190434181 : Int) * 88470418885804618188479270234660744189930075445923640012401630623386793767764068721782478162679230895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082F04LogY ^ 2) * q11EdgeS003G013082F04LogH2)) = q11EdgeS003G013082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F04LogY ^ 2) 1 4 q11EdgeS003G013082F04LogH2 q11EdgeS003G013082F04LogH1 q11EdgeS003G013082F04LogH2_exact hBridge32
theorem q11EdgeS003G013082F04LogH0_exact : hsum (q11EdgeS003G013082F04LogY ^ 2) 0 6 = q11EdgeS003G013082F04LogH0 := by
  have hBridge1 : q11EdgeS003G013082F04LogY = N3.frac (-286863777193) (1912159478359) := rfl
  have hInt2 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-286863777193 : Int) * (-286863777193 : Int) * (3656353870678162989332881 : Int) = (82290826665435146959249 : Int) * 1912159478359 * 1912159478359 := rfl
  have hBridge6 : (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) = N3.frac (82290826665435146959249) (3656353870678162989332881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F04LogY ^ 2) = (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) := pow_two q11EdgeS003G013082F04LogY
  have hBridge8 : (q11EdgeS003G013082F04LogY ^ 2) = N3.frac (82290826665435146959249) (3656353870678162989332881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F04LogH0 = N3.frac (325939233181347113212053708878506971376365539959836501686919969327177576296876694705036672773804883058813735838879213438248564) (323479158533630167516448000187106014530006276021886343735922747145215610002654222486052389315675181210362262235245170214558495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F04LogH1 = N3.frac (29894883152878301785919111478361561782407439511896422448107443094334490434361323863272278756190434181) (88470418885804618188479270234660744189930075445923640012401630623386793767764068721782478162679230895) := rfl
  have hInt19 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88470418885804618188479270234660744189930075445923640012401630623386793767764068721782478162679230895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (323479158533630167516448000187106014530006276021886343735922747145215610002654222486052389315675181210362262235245170214558495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82290826665435146959249 : Int) * (29894883152878301785919111478361561782407439511896422448107443094334490434361323863272278756190434181 : Int) * (323479158533630167516448000187106014530006276021886343735922747145215610002654222486052389315675181210362262235245170214558495 : Int) = (2460074647716945695605708691400956846359263937950157950997222181961966294222472218984283458129701848451473603634043223690069 : Int) * 3656353870678162989332881 * 88470418885804618188479270234660744189930075445923640012401630623386793767764068721782478162679230895 := rfl
  have hBridge23 : ((q11EdgeS003G013082F04LogY ^ 2) * q11EdgeS003G013082F04LogH1) = N3.frac (2460074647716945695605708691400956846359263937950157950997222181961966294222472218984283458129701848451473603634043223690069) (323479158533630167516448000187106014530006276021886343735922747145215610002654222486052389315675181210362262235245170214558495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (323479158533630167516448000187106014530006276021886343735922747145215610002654222486052389315675181210362262235245170214558495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (323479158533630167516448000187106014530006276021886343735922747145215610002654222486052389315675181210362262235245170214558495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 323479158533630167516448000187106014530006276021886343735922747145215610002654222486052389315675181210362262235245170214558495 + (2460074647716945695605708691400956846359263937950157950997222181961966294222472218984283458129701848451473603634043223690069 : Int) * 1) * (323479158533630167516448000187106014530006276021886343735922747145215610002654222486052389315675181210362262235245170214558495 : Int) = (325939233181347113212053708878506971376365539959836501686919969327177576296876694705036672773804883058813735838879213438248564 : Int) * 1 * 323479158533630167516448000187106014530006276021886343735922747145215610002654222486052389315675181210362262235245170214558495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082F04LogY ^ 2) * q11EdgeS003G013082F04LogH1)) = N3.frac (325939233181347113212053708878506971376365539959836501686919969327177576296876694705036672773804883058813735838879213438248564) (323479158533630167516448000187106014530006276021886343735922747145215610002654222486052389315675181210362262235245170214558495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (323479158533630167516448000187106014530006276021886343735922747145215610002654222486052389315675181210362262235245170214558495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (323479158533630167516448000187106014530006276021886343735922747145215610002654222486052389315675181210362262235245170214558495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (325939233181347113212053708878506971376365539959836501686919969327177576296876694705036672773804883058813735838879213438248564 : Int) * 323479158533630167516448000187106014530006276021886343735922747145215610002654222486052389315675181210362262235245170214558495 = (325939233181347113212053708878506971376365539959836501686919969327177576296876694705036672773804883058813735838879213438248564 : Int) * 323479158533630167516448000187106014530006276021886343735922747145215610002654222486052389315675181210362262235245170214558495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082F04LogY ^ 2) * q11EdgeS003G013082F04LogH1)) = q11EdgeS003G013082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F04LogY ^ 2) 0 5 q11EdgeS003G013082F04LogH1 q11EdgeS003G013082F04LogH0 q11EdgeS003G013082F04LogH1_exact hBridge32
theorem q11EdgeS003G013082F04LogP0_exact : (q11EdgeS003G013082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G013082F04LogP0 := by
  have hBridge1 : q11EdgeS003G013082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G013082F04LogP1_exact : (q11EdgeS003G013082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G013082F04LogP1 := by
  have hBridge1 : q11EdgeS003G013082F04LogP1 = N3.frac (82290826665435146959249) (3656353870678162989332881) := rfl
  have hBridge2 : q11EdgeS003G013082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082F04LogY = N3.frac (-286863777193) (1912159478359) := rfl
  have hInt4 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-286863777193 : Int) * (-286863777193 : Int) * (3656353870678162989332881 : Int) = (82290826665435146959249 : Int) * 1912159478359 * 1912159478359 := rfl
  have hBridge8 : (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) = N3.frac (82290826665435146959249) (3656353870678162989332881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F04LogY ^ 2) = (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) := pow_two q11EdgeS003G013082F04LogY
  have hBridge10 : (q11EdgeS003G013082F04LogY ^ 2) = N3.frac (82290826665435146959249) (3656353870678162989332881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (82290826665435146959249 : Int) * (3656353870678162989332881 : Int) = (82290826665435146959249 : Int) * 1 * 3656353870678162989332881 := rfl
  have hBridge15 : (q11EdgeS003G013082F04LogP0 * (q11EdgeS003G013082F04LogY ^ 2)) = N3.frac (82290826665435146959249) (3656353870678162989332881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82290826665435146959249 : Int) * 3656353870678162989332881 = (82290826665435146959249 : Int) * 3656353870678162989332881 := rfl
  have hBridge19 : (q11EdgeS003G013082F04LogP0 * (q11EdgeS003G013082F04LogY ^ 2)) = q11EdgeS003G013082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F04LogY ^ 2) 0 q11EdgeS003G013082F04LogP0 q11EdgeS003G013082F04LogP1 q11EdgeS003G013082F04LogP0_exact hBridge19
theorem q11EdgeS003G013082F04LogP2_exact : (q11EdgeS003G013082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G013082F04LogP2 := by
  have hBridge1 : q11EdgeS003G013082F04LogP2 = N3.frac (6771780153280692228219911908025313650866644001) (13368923627623184641536001365299849268993427760161) := rfl
  have hBridge2 : q11EdgeS003G013082F04LogP1 = N3.frac (82290826665435146959249) (3656353870678162989332881) := rfl
  have hBridge3 : q11EdgeS003G013082F04LogY = N3.frac (-286863777193) (1912159478359) := rfl
  have hInt4 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-286863777193 : Int) * (-286863777193 : Int) * (3656353870678162989332881 : Int) = (82290826665435146959249 : Int) * 1912159478359 * 1912159478359 := rfl
  have hBridge8 : (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) = N3.frac (82290826665435146959249) (3656353870678162989332881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F04LogY ^ 2) = (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) := pow_two q11EdgeS003G013082F04LogY
  have hBridge10 : (q11EdgeS003G013082F04LogY ^ 2) = N3.frac (82290826665435146959249) (3656353870678162989332881) := hBridge9.trans hBridge8
  have hInt11 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13368923627623184641536001365299849268993427760161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82290826665435146959249 : Int) * (82290826665435146959249 : Int) * (13368923627623184641536001365299849268993427760161 : Int) = (6771780153280692228219911908025313650866644001 : Int) * 3656353870678162989332881 * 3656353870678162989332881 := rfl
  have hBridge15 : (q11EdgeS003G013082F04LogP1 * (q11EdgeS003G013082F04LogY ^ 2)) = N3.frac (6771780153280692228219911908025313650866644001) (13368923627623184641536001365299849268993427760161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13368923627623184641536001365299849268993427760161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13368923627623184641536001365299849268993427760161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6771780153280692228219911908025313650866644001 : Int) * 13368923627623184641536001365299849268993427760161 = (6771780153280692228219911908025313650866644001 : Int) * 13368923627623184641536001365299849268993427760161 := rfl
  have hBridge19 : (q11EdgeS003G013082F04LogP1 * (q11EdgeS003G013082F04LogY ^ 2)) = q11EdgeS003G013082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F04LogY ^ 2) 1 q11EdgeS003G013082F04LogP1 q11EdgeS003G013082F04LogP2 q11EdgeS003G013082F04LogP1_exact hBridge19
theorem q11EdgeS003G013082F04LogP3_exact : (q11EdgeS003G013082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G013082F04LogP3 := by
  have hBridge1 : q11EdgeS003G013082F04LogP3 = N3.frac (557255386810055294786060212679572229090577189511847197615636537315249) (48881515652660779277276643864629169148759762927422531288768160107459153841) := rfl
  have hBridge2 : q11EdgeS003G013082F04LogP2 = N3.frac (6771780153280692228219911908025313650866644001) (13368923627623184641536001365299849268993427760161) := rfl
  have hBridge3 : q11EdgeS003G013082F04LogY = N3.frac (-286863777193) (1912159478359) := rfl
  have hInt4 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-286863777193 : Int) * (-286863777193 : Int) * (3656353870678162989332881 : Int) = (82290826665435146959249 : Int) * 1912159478359 * 1912159478359 := rfl
  have hBridge8 : (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) = N3.frac (82290826665435146959249) (3656353870678162989332881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F04LogY ^ 2) = (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) := pow_two q11EdgeS003G013082F04LogY
  have hBridge10 : (q11EdgeS003G013082F04LogY ^ 2) = N3.frac (82290826665435146959249) (3656353870678162989332881) := hBridge9.trans hBridge8
  have hInt11 : (13368923627623184641536001365299849268993427760161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48881515652660779277276643864629169148759762927422531288768160107459153841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6771780153280692228219911908025313650866644001 : Int) * (82290826665435146959249 : Int) * (48881515652660779277276643864629169148759762927422531288768160107459153841 : Int) = (557255386810055294786060212679572229090577189511847197615636537315249 : Int) * 13368923627623184641536001365299849268993427760161 * 3656353870678162989332881 := rfl
  have hBridge15 : (q11EdgeS003G013082F04LogP2 * (q11EdgeS003G013082F04LogY ^ 2)) = N3.frac (557255386810055294786060212679572229090577189511847197615636537315249) (48881515652660779277276643864629169148759762927422531288768160107459153841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48881515652660779277276643864629169148759762927422531288768160107459153841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48881515652660779277276643864629169148759762927422531288768160107459153841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (557255386810055294786060212679572229090577189511847197615636537315249 : Int) * 48881515652660779277276643864629169148759762927422531288768160107459153841 = (557255386810055294786060212679572229090577189511847197615636537315249 : Int) * 48881515652660779277276643864629169148759762927422531288768160107459153841 := rfl
  have hBridge19 : (q11EdgeS003G013082F04LogP2 * (q11EdgeS003G013082F04LogY ^ 2)) = q11EdgeS003G013082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F04LogY ^ 2) 2 q11EdgeS003G013082F04LogP2 q11EdgeS003G013082F04LogP3 q11EdgeS003G013082F04LogP2_exact hBridge19
theorem q11EdgeS003G013082F04LogP4_exact : (q11EdgeS003G013082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G013082F04LogP4 := by
  have hBridge1 : q11EdgeS003G013082F04LogP4 = N3.frac (45857006444366275529400680083331419915980496176789103187568748308553526162582899124469288001) (178728118961221450885816707544769180181676920092775030328084102269468270237907209538954501338745921) := rfl
  have hBridge2 : q11EdgeS003G013082F04LogP3 = N3.frac (557255386810055294786060212679572229090577189511847197615636537315249) (48881515652660779277276643864629169148759762927422531288768160107459153841) := rfl
  have hBridge3 : q11EdgeS003G013082F04LogY = N3.frac (-286863777193) (1912159478359) := rfl
  have hInt4 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-286863777193 : Int) * (-286863777193 : Int) * (3656353870678162989332881 : Int) = (82290826665435146959249 : Int) * 1912159478359 * 1912159478359 := rfl
  have hBridge8 : (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) = N3.frac (82290826665435146959249) (3656353870678162989332881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F04LogY ^ 2) = (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) := pow_two q11EdgeS003G013082F04LogY
  have hBridge10 : (q11EdgeS003G013082F04LogY ^ 2) = N3.frac (82290826665435146959249) (3656353870678162989332881) := hBridge9.trans hBridge8
  have hInt11 : (48881515652660779277276643864629169148759762927422531288768160107459153841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178728118961221450885816707544769180181676920092775030328084102269468270237907209538954501338745921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (557255386810055294786060212679572229090577189511847197615636537315249 : Int) * (82290826665435146959249 : Int) * (178728118961221450885816707544769180181676920092775030328084102269468270237907209538954501338745921 : Int) = (45857006444366275529400680083331419915980496176789103187568748308553526162582899124469288001 : Int) * 48881515652660779277276643864629169148759762927422531288768160107459153841 * 3656353870678162989332881 := rfl
  have hBridge15 : (q11EdgeS003G013082F04LogP3 * (q11EdgeS003G013082F04LogY ^ 2)) = N3.frac (45857006444366275529400680083331419915980496176789103187568748308553526162582899124469288001) (178728118961221450885816707544769180181676920092775030328084102269468270237907209538954501338745921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (178728118961221450885816707544769180181676920092775030328084102269468270237907209538954501338745921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (178728118961221450885816707544769180181676920092775030328084102269468270237907209538954501338745921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45857006444366275529400680083331419915980496176789103187568748308553526162582899124469288001 : Int) * 178728118961221450885816707544769180181676920092775030328084102269468270237907209538954501338745921 = (45857006444366275529400680083331419915980496176789103187568748308553526162582899124469288001 : Int) * 178728118961221450885816707544769180181676920092775030328084102269468270237907209538954501338745921 := rfl
  have hBridge19 : (q11EdgeS003G013082F04LogP3 * (q11EdgeS003G013082F04LogY ^ 2)) = q11EdgeS003G013082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F04LogY ^ 2) 3 q11EdgeS003G013082F04LogP3 q11EdgeS003G013082F04LogP4 q11EdgeS003G013082F04LogP3_exact hBridge19
theorem q11EdgeS003G013082F04LogP5_exact : (q11EdgeS003G013082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G013082F04LogP5 := by
  have hBridge1 : q11EdgeS003G013082F04LogP5 = N3.frac (3773610968709087682276070258153965655691894177711187758642738898014618392443260039472087155160155061709523191671249) (653493249562889227305955555933547504101022779842194633809944943727708303035665095931418968314495315576489418657060949928401) := rfl
  have hBridge2 : q11EdgeS003G013082F04LogP4 = N3.frac (45857006444366275529400680083331419915980496176789103187568748308553526162582899124469288001) (178728118961221450885816707544769180181676920092775030328084102269468270237907209538954501338745921) := rfl
  have hBridge3 : q11EdgeS003G013082F04LogY = N3.frac (-286863777193) (1912159478359) := rfl
  have hInt4 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-286863777193 : Int) * (-286863777193 : Int) * (3656353870678162989332881 : Int) = (82290826665435146959249 : Int) * 1912159478359 * 1912159478359 := rfl
  have hBridge8 : (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) = N3.frac (82290826665435146959249) (3656353870678162989332881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F04LogY ^ 2) = (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) := pow_two q11EdgeS003G013082F04LogY
  have hBridge10 : (q11EdgeS003G013082F04LogY ^ 2) = N3.frac (82290826665435146959249) (3656353870678162989332881) := hBridge9.trans hBridge8
  have hInt11 : (178728118961221450885816707544769180181676920092775030328084102269468270237907209538954501338745921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (653493249562889227305955555933547504101022779842194633809944943727708303035665095931418968314495315576489418657060949928401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45857006444366275529400680083331419915980496176789103187568748308553526162582899124469288001 : Int) * (82290826665435146959249 : Int) * (653493249562889227305955555933547504101022779842194633809944943727708303035665095931418968314495315576489418657060949928401 : Int) = (3773610968709087682276070258153965655691894177711187758642738898014618392443260039472087155160155061709523191671249 : Int) * 178728118961221450885816707544769180181676920092775030328084102269468270237907209538954501338745921 * 3656353870678162989332881 := rfl
  have hBridge15 : (q11EdgeS003G013082F04LogP4 * (q11EdgeS003G013082F04LogY ^ 2)) = N3.frac (3773610968709087682276070258153965655691894177711187758642738898014618392443260039472087155160155061709523191671249) (653493249562889227305955555933547504101022779842194633809944943727708303035665095931418968314495315576489418657060949928401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (653493249562889227305955555933547504101022779842194633809944943727708303035665095931418968314495315576489418657060949928401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (653493249562889227305955555933547504101022779842194633809944943727708303035665095931418968314495315576489418657060949928401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3773610968709087682276070258153965655691894177711187758642738898014618392443260039472087155160155061709523191671249 : Int) * 653493249562889227305955555933547504101022779842194633809944943727708303035665095931418968314495315576489418657060949928401 = (3773610968709087682276070258153965655691894177711187758642738898014618392443260039472087155160155061709523191671249 : Int) * 653493249562889227305955555933547504101022779842194633809944943727708303035665095931418968314495315576489418657060949928401 := rfl
  have hBridge19 : (q11EdgeS003G013082F04LogP4 * (q11EdgeS003G013082F04LogY ^ 2)) = q11EdgeS003G013082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F04LogY ^ 2) 4 q11EdgeS003G013082F04LogP4 q11EdgeS003G013082F04LogP5 q11EdgeS003G013082F04LogP4_exact hBridge19
theorem q11EdgeS003G013082F04LogP6_exact : (q11EdgeS003G013082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G013082F04LogP6 := by
  have hBridge1 : q11EdgeS003G013082F04LogP6 = N3.frac (310533566128824348610889123082925143659097519026699164518387592901075574319473372072341375356998150938440203880322558091615974404807932001) (2389402572501320770273867659259079245636500564203520931671749264646700792896694569252572682070750383567169479750142844524347413192474864223705053281) := rfl
  have hBridge2 : q11EdgeS003G013082F04LogP5 = N3.frac (3773610968709087682276070258153965655691894177711187758642738898014618392443260039472087155160155061709523191671249) (653493249562889227305955555933547504101022779842194633809944943727708303035665095931418968314495315576489418657060949928401) := rfl
  have hBridge3 : q11EdgeS003G013082F04LogY = N3.frac (-286863777193) (1912159478359) := rfl
  have hInt4 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-286863777193 : Int) * (-286863777193 : Int) * (3656353870678162989332881 : Int) = (82290826665435146959249 : Int) * 1912159478359 * 1912159478359 := rfl
  have hBridge8 : (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) = N3.frac (82290826665435146959249) (3656353870678162989332881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F04LogY ^ 2) = (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) := pow_two q11EdgeS003G013082F04LogY
  have hBridge10 : (q11EdgeS003G013082F04LogY ^ 2) = N3.frac (82290826665435146959249) (3656353870678162989332881) := hBridge9.trans hBridge8
  have hInt11 : (653493249562889227305955555933547504101022779842194633809944943727708303035665095931418968314495315576489418657060949928401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2389402572501320770273867659259079245636500564203520931671749264646700792896694569252572682070750383567169479750142844524347413192474864223705053281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3773610968709087682276070258153965655691894177711187758642738898014618392443260039472087155160155061709523191671249 : Int) * (82290826665435146959249 : Int) * (2389402572501320770273867659259079245636500564203520931671749264646700792896694569252572682070750383567169479750142844524347413192474864223705053281 : Int) = (310533566128824348610889123082925143659097519026699164518387592901075574319473372072341375356998150938440203880322558091615974404807932001 : Int) * 653493249562889227305955555933547504101022779842194633809944943727708303035665095931418968314495315576489418657060949928401 * 3656353870678162989332881 := rfl
  have hBridge15 : (q11EdgeS003G013082F04LogP5 * (q11EdgeS003G013082F04LogY ^ 2)) = N3.frac (310533566128824348610889123082925143659097519026699164518387592901075574319473372072341375356998150938440203880322558091615974404807932001) (2389402572501320770273867659259079245636500564203520931671749264646700792896694569252572682070750383567169479750142844524347413192474864223705053281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2389402572501320770273867659259079245636500564203520931671749264646700792896694569252572682070750383567169479750142844524347413192474864223705053281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2389402572501320770273867659259079245636500564203520931671749264646700792896694569252572682070750383567169479750142844524347413192474864223705053281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (310533566128824348610889123082925143659097519026699164518387592901075574319473372072341375356998150938440203880322558091615974404807932001 : Int) * 2389402572501320770273867659259079245636500564203520931671749264646700792896694569252572682070750383567169479750142844524347413192474864223705053281 = (310533566128824348610889123082925143659097519026699164518387592901075574319473372072341375356998150938440203880322558091615974404807932001 : Int) * 2389402572501320770273867659259079245636500564203520931671749264646700792896694569252572682070750383567169479750142844524347413192474864223705053281 := rfl
  have hBridge19 : (q11EdgeS003G013082F04LogP5 * (q11EdgeS003G013082F04LogY ^ 2)) = q11EdgeS003G013082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F04LogY ^ 2) 5 q11EdgeS003G013082F04LogP5 q11EdgeS003G013082F04LogP6 q11EdgeS003G013082F04LogP5_exact hBridge19
def q11EdgeS003G013082F04LogPositive : QI := ⟨((1060083021361 : Rat) / 274877906944), ((2120166042767 : Rat) / 549755813888)⟩
theorem q11EdgeS003G013082F04LogPositive_exact : logPos q11EdgeS003G013082F04LogArgument q11EdgeS003G013082F04LogK = q11EdgeS003G013082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G013082F04LogArgument q11EdgeS003G013082F04LogK q11EdgeS003G013082F04LogDown q11EdgeS003G013082F04LogUp q11EdgeS003G013082F04LogY q11EdgeS003G013082F04LogH0 q11EdgeS003G013082F04LogP6 q11EdgeS003G013082F04LogPositive
    q11EdgeS003G013082F04LogDown_exact q11EdgeS003G013082F04LogUp_exact q11EdgeS003G013082F04LogY_exact q11EdgeS003G013082F04LogH0_exact q11EdgeS003G013082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F04LogDown = N3.frac (812647850583) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G013082F04LogUp = N3.frac (101580981323) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G013082F04LogY = N3.frac (-286863777193) (1912159478359) := rfl
  have hBridge7 : q11EdgeS003G013082F04LogH0 = N3.frac (325939233181347113212053708878506971376365539959836501686919969327177576296876694705036672773804883058813735838879213438248564) (323479158533630167516448000187106014530006276021886343735922747145215610002654222486052389315675181210362262235245170214558495) := rfl
  have hBridge8 : q11EdgeS003G013082F04LogP6 = N3.frac (310533566128824348610889123082925143659097519026699164518387592901075574319473372072341375356998150938440203880322558091615974404807932001) (2389402572501320770273867659259079245636500564203520931671749264646700792896694569252572682070750383567169479750142844524347413192474864223705053281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (812647850583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 812647850582 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G013082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1912159478359 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1912159478358 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-286863777193 : Int) * 1 < (0 : Int) * 1912159478359 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 286863777192 rfl
  have hBridge16 : q11EdgeS003G013082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G013082F04LogY) = N3.frac (286863777193) (1912159478359) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-286863777193) (1912159478359))
  have hInt18 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (323479158533630167516448000187106014530006276021886343735922747145215610002654222486052389315675181210362262235245170214558495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (618543739041674524476876994590325371141528275311006360705267807430717737245259280674378664907007039485089101601165570021944335906692109705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-286863777193 : Int) * (325939233181347113212053708878506971376365539959836501686919969327177576296876694705036672773804883058813735838879213438248564 : Int) * (618543739041674524476876994590325371141528275311006360705267807430717737245259280674378664907007039485089101601165570021944335906692109705 : Int) = (-93500159565791230848056321705673309743406952801161676388625178723493862366372994171659922953478813260638963832572205630588827527448200852 : Int) * 1912159478359 * 323479158533630167516448000187106014530006276021886343735922747145215610002654222486052389315675181210362262235245170214558495 := rfl
  have hBridge22 : (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogH0) = N3.frac (-93500159565791230848056321705673309743406952801161676388625178723493862366372994171659922953478813260638963832572205630588827527448200852) (618543739041674524476876994590325371141528275311006360705267807430717737245259280674378664907007039485089101601165570021944335906692109705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (618543739041674524476876994590325371141528275311006360705267807430717737245259280674378664907007039485089101601165570021944335906692109705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (618543739041674524476876994590325371141528275311006360705267807430717737245259280674378664907007039485089101601165570021944335906692109705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-93500159565791230848056321705673309743406952801161676388625178723493862366372994171659922953478813260638963832572205630588827527448200852 : Int) * (618543739041674524476876994590325371141528275311006360705267807430717737245259280674378664907007039485089101601165570021944335906692109705 : Int) = (-187000319131582461696112643411346619486813905602323352777250357446987724732745988343319845906957626521277927665144411261177655054896401704 : Int) * 1 * 618543739041674524476876994590325371141528275311006360705267807430717737245259280674378664907007039485089101601165570021944335906692109705 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogH0)) = N3.frac (-187000319131582461696112643411346619486813905602323352777250357446987724732745988343319845906957626521277927665144411261177655054896401704) (618543739041674524476876994590325371141528275311006360705267807430717737245259280674378664907007039485089101601165570021944335906692109705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2389402572501320770273867659259079245636500564203520931671749264646700792896694569252572682070750383567169479750142844524347413192474864223705053281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4568918776623778201925410856898241326770934145777613773016589755703877228575695180117347580267139605373497958037178555241412589085013771238219206164069261445879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (286863777193 : Int) * (310533566128824348610889123082925143659097519026699164518387592901075574319473372072341375356998150938440203880322558091615974404807932001 : Int) * (4568918776623778201925410856898241326770934145777613773016589755703877228575695180117347580267139605373497958037178555241412589085013771238219206164069261445879 : Int) = (89080831724926799474947456457687391673320867445534107348641989601589732041635922007256524978245098404117694504878344341365124162980413393493958653193 : Int) * 1912159478359 * 2389402572501320770273867659259079245636500564203520931671749264646700792896694569252572682070750383567169479750142844524347413192474864223705053281 := rfl
  have hBridge32 : ((-q11EdgeS003G013082F04LogY) * q11EdgeS003G013082F04LogP6) = N3.frac (89080831724926799474947456457687391673320867445534107348641989601589732041635922007256524978245098404117694504878344341365124162980413393493958653193) (4568918776623778201925410856898241326770934145777613773016589755703877228575695180117347580267139605373497958037178555241412589085013771238219206164069261445879) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1912159478359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-286863777193 : Int) * (-286863777193 : Int) * (3656353870678162989332881 : Int) = (82290826665435146959249 : Int) * 1912159478359 * 1912159478359 := rfl
  have hBridge37 : (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) = N3.frac (82290826665435146959249) (3656353870678162989332881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G013082F04LogY ^ 2) = (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogY) := pow_two q11EdgeS003G013082F04LogY
  have hBridge39 : (q11EdgeS003G013082F04LogY ^ 2) = N3.frac (82290826665435146959249) (3656353870678162989332881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3656353870678162989332881 - (82290826665435146959249 : Int) * 1) * (3656353870678162989332881 : Int) = (3574063044012727842373632 : Int) * 1 * 3656353870678162989332881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G013082F04LogY ^ 2)) = N3.frac (3574063044012727842373632) (3656353870678162989332881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4568918776623778201925410856898241326770934145777613773016589755703877228575695180117347580267139605373497958037178555241412589085013771238219206164069261445879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3656353870678162989332881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4466089532958185092971310904985162803843323886394704284530654402105233213873290468663695533095093771966752579187628122744686694120720080569067983936285036249088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3574063044012727842373632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (89080831724926799474947456457687391673320867445534107348641989601589732041635922007256524978245098404117694504878344341365124162980413393493958653193 : Int) * 3656353870678162989332881 * (4466089532958185092971310904985162803843323886394704284530654402105233213873290468663695533095093771966752579187628122744686694120720080569067983936285036249088 : Int) = (89080831724926799474947456457687391673320867445534107348641989601589732041635922007256524978245098404117694504878344341365124162980413393493958653193 : Int) * 4568918776623778201925410856898241326770934145777613773016589755703877228575695180117347580267139605373497958037178555241412589085013771238219206164069261445879 * (3574063044012727842373632 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G013082F04LogY) * q11EdgeS003G013082F04LogP6) / ((1 : Rat) - (q11EdgeS003G013082F04LogY ^ 2))) = N3.frac (89080831724926799474947456457687391673320867445534107348641989601589732041635922007256524978245098404117694504878344341365124162980413393493958653193) (4466089532958185092971310904985162803843323886394704284530654402105233213873290468663695533095093771966752579187628122744686694120720080569067983936285036249088) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4466089532958185092971310904985162803843323886394704284530654402105233213873290468663695533095093771966752579187628122744686694120720080569067983936285036249088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2233044766479092546485655452492581401921661943197352142265327201052616606936645234331847766547546885983376289593814061372343347060360040284533991968142518124544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (89080831724926799474947456457687391673320867445534107348641989601589732041635922007256524978245098404117694504878344341365124162980413393493958653193 : Int) * (2233044766479092546485655452492581401921661943197352142265327201052616606936645234331847766547546885983376289593814061372343347060360040284533991968142518124544 : Int) = (89080831724926799474947456457687391673320867445534107348641989601589732041635922007256524978245098404117694504878344341365124162980413393493958653193 : Int) * 1 * 4466089532958185092971310904985162803843323886394704284530654402105233213873290468663695533095093771966752579187628122744686694120720080569067983936285036249088 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G013082F04LogY) * q11EdgeS003G013082F04LogP6) / ((1 : Rat) - (q11EdgeS003G013082F04LogY ^ 2)))) = N3.frac (89080831724926799474947456457687391673320867445534107348641989601589732041635922007256524978245098404117694504878344341365124162980413393493958653193) (2233044766479092546485655452492581401921661943197352142265327201052616606936645234331847766547546885983376289593814061372343347060360040284533991968142518124544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G013082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G013082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G013082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G013082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((101580981323 : Int) * 1099511627776 - (812647850583 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G013082F04LogUp - q11EdgeS003G013082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (812647850583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (812647850583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (812647850583 : Int) = (1 : Int) * 1099511627776 * (812647850583 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G013082F04LogUp - q11EdgeS003G013082F04LogDown) / q11EdgeS003G013082F04LogDown) = N3.frac (1) (812647850583) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (618543739041674524476876994590325371141528275311006360705267807430717737245259280674378664907007039485089101601165570021944335906692109705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2233044766479092546485655452492581401921661943197352142265327201052616606936645234331847766547546885983376289593814061372343347060360040284533991968142518124544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (368452386469050270170133149661275931317074220627563103473778988173681740144546463664754881480345236187257087782979320126436652264959406646948108674743515490549760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-187000319131582461696112643411346619486813905602323352777250357446987724732745988343319845906957626521277927665144411261177655054896401704 : Int) * 2233044766479092546485655452492581401921661943197352142265327201052616606936645234331847766547546885983376289593814061372343347060360040284533991968142518124544 - (89080831724926799474947456457687391673320867445534107348641989601589732041635922007256524978245098404117694504878344341365124162980413393493958653193 : Int) * 618543739041674524476876994590325371141528275311006360705267807430717737245259280674378664907007039485089101601165570021944335906692109705) * (368452386469050270170133149661275931317074220627563103473778988173681740144546463664754881480345236187257087782979320126436652264959406646948108674743515490549760 : Int) = (-111391821652494197263337491796342102823874377173047777179405095401215161413904072831384101508021473503829292062990098630891591898555836682666864762714519032688333 : Int) * 618543739041674524476876994590325371141528275311006360705267807430717737245259280674378664907007039485089101601165570021944335906692109705 * 2233044766479092546485655452492581401921661943197352142265327201052616606936645234331847766547546885983376289593814061372343347060360040284533991968142518124544 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082F04LogY) * q11EdgeS003G013082F04LogP6) / ((1 : Rat) - (q11EdgeS003G013082F04LogY ^ 2))))) = N3.frac (-111391821652494197263337491796342102823874377173047777179405095401215161413904072831384101508021473503829292062990098630891591898555836682666864762714519032688333) (368452386469050270170133149661275931317074220627563103473778988173681740144546463664754881480345236187257087782979320126436652264959406646948108674743515490549760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G013082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (368452386469050270170133149661275931317074220627563103473778988173681740144546463664754881480345236187257087782979320126436652264959406646948108674743515490549760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (35138357779412295357716860738875954753596708357578573558214091126793073667959829679942596576723598116613110330865795147555985666747990288443384997820235776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-111391821652494197263337491796342102823874377173047777179405095401215161413904072831384101508021473503829292062990098630891591898555836682666864762714519032688333 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 368452386469050270170133149661275931317074220627563103473778988173681740144546463664754881480345236187257087782979320126436652264959406646948108674743515490549760) * (35138357779412295357716860738875954753596708357578573558214091126793073667959829679942596576723598116613110330865795147555985666747990288443384997820235776000000000000000000000 : Int) = (135513169809068587140819977896146965928743289444468992644950221780179758782703342772076237377105484108142507516179180150971353304279968013103402230634500696602836735618792287427 : Int) * 368452386469050270170133149661275931317074220627563103473778988173681740144546463664754881480345236187257087782979320126436652264959406646948108674743515490549760 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082F04LogY) * q11EdgeS003G013082F04LogP6) / ((1 : Rat) - (q11EdgeS003G013082F04LogY ^ 2))))) + ((q11EdgeS003G013082F04LogK : Rat) * L2.lo)) = N3.frac (135513169809068587140819977896146965928743289444468992644950221780179758782703342772076237377105484108142507516179180150971353304279968013103402230634500696602836735618792287427) (35138357779412295357716860738875954753596708357578573558214091126793073667959829679942596576723598116613110330865795147555985666747990288443384997820235776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (618543739041674524476876994590325371141528275311006360705267807430717737245259280674378664907007039485089101601165570021944335906692109705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2233044766479092546485655452492581401921661943197352142265327201052616606936645234331847766547546885983376289593814061372343347060360040284533991968142518124544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (368452386469050270170133149661275931317074220627563103473778988173681740144546463664754881480345236187257087782979320126436652264959406646948108674743515490549760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-187000319131582461696112643411346619486813905602323352777250357446987724732745988343319845906957626521277927665144411261177655054896401704 : Int) * 2233044766479092546485655452492581401921661943197352142265327201052616606936645234331847766547546885983376289593814061372343347060360040284533991968142518124544 + (89080831724926799474947456457687391673320867445534107348641989601589732041635922007256524978245098404117694504878344341365124162980413393493958653193 : Int) * 618543739041674524476876994590325371141528275311006360705267807430717737245259280674378664907007039485089101601165570021944335906692109705) * (368452386469050270170133149661275931317074220627563103473778988173681740144546463664754881480345236187257087782979320126436652264959406646948108674743515490549760 : Int) = (-111391821623097522794111647969609442192837537920851890922378839976163304845379461257644247245626820261008409589631259444281738265905345708883328342861512677134643 : Int) * 618543739041674524476876994590325371141528275311006360705267807430717737245259280674378664907007039485089101601165570021944335906692109705 * 2233044766479092546485655452492581401921661943197352142265327201052616606936645234331847766547546885983376289593814061372343347060360040284533991968142518124544 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082F04LogY) * q11EdgeS003G013082F04LogP6) / ((1 : Rat) - (q11EdgeS003G013082F04LogY ^ 2))))) = N3.frac (-111391821623097522794111647969609442192837537920851890922378839976163304845379461257644247245626820261008409589631259444281738265905345708883328342861512677134643) (368452386469050270170133149661275931317074220627563103473778988173681740144546463664754881480345236187257087782979320126436652264959406646948108674743515490549760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (368452386469050270170133149661275931317074220627563103473778988173681740144546463664754881480345236187257087782979320126436652264959406646948108674743515490549760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (812647850583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (368452386469050270170133149661275931317074220627563103473778988173681740144546463664754881480345236187257087782979320126436652264959406646948108674743515490549760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-111391821623097522794111647969609442192837537920851890922378839976163304845379461257644247245626820261008409589631259444281738265905345708883328342861512677134643 : Int) * 812647850583 + (1 : Int) * 368452386469050270170133149661275931317074220627563103473778988173681740144546463664754881480345236187257087782979320126436652264959406646948108674743515490549760) * (368452386469050270170133149661275931317074220627563103473778988173681740144546463664754881480345236187257087782979320126436652264959406646948108674743515490549760 : Int) = (-111391821622644125438535404690470534340040914324128362196205816991958145638495355279229226916404515631095536951196232095627141596682869092341174765265912599023923 : Int) * 368452386469050270170133149661275931317074220627563103473778988173681740144546463664754881480345236187257087782979320126436652264959406646948108674743515490549760 * 812647850583 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082F04LogY) * q11EdgeS003G013082F04LogP6) / ((1 : Rat) - (q11EdgeS003G013082F04LogY ^ 2))))) + ((q11EdgeS003G013082F04LogUp - q11EdgeS003G013082F04LogDown) / q11EdgeS003G013082F04LogDown)) = N3.frac (-111391821622644125438535404690470534340040914324128362196205816991958145638495355279229226916404515631095536951196232095627141596682869092341174765265912599023923) (368452386469050270170133149661275931317074220627563103473778988173681740144546463664754881480345236187257087782979320126436652264959406646948108674743515490549760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G013082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (368452386469050270170133149661275931317074220627563103473778988173681740144546463664754881480345236187257087782979320126436652264959406646948108674743515490549760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (35138357779412295357716860738875954753596708357578573558214091126793073667959829679942596576723598116613110330865795147555985666747990288443384997820235776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-111391821622644125438535404690470534340040914324128362196205816991958145638495355279229226916404515631095536951196232095627141596682869092341174765265912599023923 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 368452386469050270170133149661275931317074220627563103473778988173681740144546463664754881480345236187257087782979320126436652264959406646948108674743515490549760) * (35138357779412295357716860738875954753596708357578573558214091126793073667959829679942596576723598116613110330865795147555985666747990288443384997820235776000000000000000000000 : Int) = (135513169811915311825250367436312473255332326552593446244031425596881876168210105417911824404892143029834619904854482461189019246335750666061729515546453943057657240002686358333 : Int) * 368452386469050270170133149661275931317074220627563103473778988173681740144546463664754881480345236187257087782979320126436652264959406646948108674743515490549760 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082F04LogY) * q11EdgeS003G013082F04LogP6) / ((1 : Rat) - (q11EdgeS003G013082F04LogY ^ 2))))) + ((q11EdgeS003G013082F04LogUp - q11EdgeS003G013082F04LogDown) / q11EdgeS003G013082F04LogDown)) + ((q11EdgeS003G013082F04LogK : Rat) * L2.hi)) = N3.frac (135513169811915311825250367436312473255332326552593446244031425596881876168210105417911824404892143029834619904854482461189019246335750666061729515546453943057657240002686358333) (35138357779412295357716860738875954753596708357578573558214091126793073667959829679942596576723598116613110330865795147555985666747990288443384997820235776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (35138357779412295357716860738875954753596708357578573558214091126793073667959829679942596576723598116613110330865795147555985666747990288443384997820235776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4240332085444 : Int) * 35138357779412295357716860738875954753596708357578573558214091126793073667959829679942596576723598116613110330865795147555985666747990288443384997820235776000000000000000000000 ≤ (135513169809068587140819977896146965928743289444468992644950221780179758782703342772076237377105484108142507516179180150971353304279968013103402230634500696602836735618792287427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1762070749059556614086442090830293499803984815477412116125142742357693471990317283873436414847223501067043752293697107985392325536483674945471956933288015388466564095228772352 rfl
  have hInt115 : (135513169809068587140819977896146965928743289444468992644950221780179758782703342772076237377105484108142507516179180150971353304279968013103402230634500696602836735618792287427 : Int) * 1099511627776 < ((4240332085444 : Int)+1) * 35138357779412295357716860738875954753596708357578573558214091126793073667959829679942596576723598116613110330865795147555985666747990288443384997820235776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33376287030352738743630418648045661253792723542101161442088948384435380195969512396069160161876374615546066578572098039570593341211506613497913040886947760611533435904771227647 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082F04LogY) * q11EdgeS003G013082F04LogP6) / ((1 : Rat) - (q11EdgeS003G013082F04LogY ^ 2))))) + ((q11EdgeS003G013082F04LogK : Rat) * L2.lo))) = N3.frac (4240332085444) 1099511627776 := root129_rdn_cert (4240332085444 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (35138357779412295357716860738875954753596708357578573558214091126793073667959829679942596576723598116613110330865795147555985666747990288443384997820235776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4240332085534 : Int)-1) * 35138357779412295357716860738875954753596708357578573558214091126793073667959829679942596576723598116613110330865795147555985666747990288443384997820235776000000000000000000000 < (135513169811915311825250367436312473255332326552593446244031425596881876168210105417911824404892143029834619904854482461189019246335750666061729515546453943057657240002686358333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4455119989542796446426929437636556980082632107340471942840055102144044402324356359201434532654399894817455741557125796652748532839482931180446000079697968425180463506451857407 rfl
  have hInt119 : (135513169811915311825250367436312473255332326552593446244031425596881876168210105417911824404892143029834619904854482461189019246335750666061729515546453943057657240002686358333 : Int) * 1099511627776 ≤ (4240332085534 : Int) * 35138357779412295357716860738875954753596708357578573558214091126793073667959829679942596576723598116613110330865795147555985666747990288443384997820235776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30683237789869498911289931301239397773514076250238101615374036024649029265635473320741162044069198221795654589308669350903237133908507357262938997740537807574819536493548142592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082F04LogY) * q11EdgeS003G013082F04LogP6) / ((1 : Rat) - (q11EdgeS003G013082F04LogY ^ 2))))) + ((q11EdgeS003G013082F04LogUp - q11EdgeS003G013082F04LogDown) / q11EdgeS003G013082F04LogDown)) + ((q11EdgeS003G013082F04LogK : Rat) * L2.hi))) = N3.frac (4240332085534) 1099511627776 := root129_rup_cert (4240332085534 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G013082F04LogPositive.lo = N3.frac (1060083021361) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G013082F04LogPositive.hi = N3.frac (2120166042767) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4240332085444 : Int) * 274877906944 = (1060083021361 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082F04LogY) * q11EdgeS003G013082F04LogP6) / ((1 : Rat) - (q11EdgeS003G013082F04LogY ^ 2))))) + ((q11EdgeS003G013082F04LogK : Rat) * L2.lo))) = q11EdgeS003G013082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4240332085534 : Int) * 549755813888 = (2120166042767 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G013082F04LogY * q11EdgeS003G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082F04LogY) * q11EdgeS003G013082F04LogP6) / ((1 : Rat) - (q11EdgeS003G013082F04LogY ^ 2))))) + ((q11EdgeS003G013082F04LogUp - q11EdgeS003G013082F04LogDown) / q11EdgeS003G013082F04LogDown)) + ((q11EdgeS003G013082F04LogK : Rat) * L2.hi))) = q11EdgeS003G013082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G013082F04LogValue : QI := ⟨((1060083021361 : Rat) / 274877906944), ((2120166042767 : Rat) / 549755813888)⟩
theorem q11EdgeS003G013082F04LogValue_exact : logI q11EdgeS003G013082F04LogArgument = q11EdgeS003G013082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G013082F04LogArgument q11EdgeS003G013082F04LogK q11EdgeS003G013082F04LogPositive q11EdgeS003G013082F04LogValue q11EdgeS003G013082F04LogK_exact q11EdgeS003G013082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F04LogArgument = N3.frac (75897034751349217884088994932937853971404121) (1604509416404629581060776268527628025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1604509416404629581060776268527628025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1604509416404629581060776268527628024999999 rfl
  have hInt7 : (0 : Int) * 1604509416404629581060776268527628025000000 < (75897034751349217884088994932937853971404121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75897034751349217884088994932937853971404120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G013082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082F04LogPositive.lo = N3.frac (1060083021361) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G013082F04LogPositive.hi = N3.frac (2120166042767) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G013082F04LogValue.lo = N3.frac (1060083021361) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G013082F04LogValue.hi = N3.frac (2120166042767) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1060083021361 : Int) * 274877906944 = (1060083021361 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G013082F04LogPositive.lo = q11EdgeS003G013082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2120166042767 : Int) * 549755813888 = (2120166042767 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G013082F04LogPositive.hi = q11EdgeS003G013082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G013082F04AtanMagnitude : Rat := ((8705608224102725117989 : Rat) / 330787242475000000000)
def q11EdgeS003G013082F04AtanReduced : Rat := ((330787242475000000000 : Rat) / 8705608224102725117989)
def q11EdgeS003G013082F04AtanRatio : Rat := ((330787242475000000000 : Rat) / 8705608224102725117989)
def q11EdgeS003G013082F04AtanDown : Rat := ((41778174489 : Rat) / 1099511627776)
def q11EdgeS003G013082F04AtanUp : Rat := ((20889087245 : Rat) / 549755813888)
def q11EdgeS003G013082F04AtanIndex : Nat := 0
theorem q11EdgeS003G013082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G013082F04AtanArgument = q11EdgeS003G013082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G013082F04AtanArgument = N3.frac (8705608224102725117989) (330787242475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (0 : Int) * 330787242475000000000 ≤ (8705608224102725117989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8705608224102725117989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G013082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G013082F04AtanMagnitude = N3.frac (8705608224102725117989) (330787242475000000000) := rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8705608224102725117989 : Int) * 330787242475000000000 = (8705608224102725117989 : Int) * 330787242475000000000 := rfl
  have hBridge11 : q11EdgeS003G013082F04AtanArgument = q11EdgeS003G013082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G013082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G013082F04AtanMagnitude = q11EdgeS003G013082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G013082F04AtanMagnitude = N3.frac (8705608224102725117989) (330787242475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (1 : Int) * 330787242475000000000 < (8705608224102725117989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8374820981627725117988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G013082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8705608224102725117989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8705608224102725117989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 330787242475000000000 * (8705608224102725117989 : Int) = (330787242475000000000 : Int) * 1 * (8705608224102725117989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G013082F04AtanMagnitude) = N3.frac (330787242475000000000) (8705608224102725117989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G013082F04AtanReduced = N3.frac (330787242475000000000) (8705608224102725117989) := rfl
  have hInt14 : (8705608224102725117989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8705608224102725117989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (330787242475000000000 : Int) * 8705608224102725117989 = (330787242475000000000 : Int) * 8705608224102725117989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G013082F04AtanMagnitude) = q11EdgeS003G013082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G013082F04AtanIndex_exact : atIdx q11EdgeS003G013082F04AtanReduced = q11EdgeS003G013082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G013082F04AtanReduced = N3.frac (330787242475000000000) (8705608224102725117989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8705608224102725117989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8705608224102725117988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (330787242475000000000 : Int) * 8 < (1 : Int) * 8705608224102725117989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6059310284302725117988 rfl
  have hBridge13 : q11EdgeS003G013082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G013082F04AtanIndex]
theorem q11EdgeS003G013082F04AtanRatio_exact : (q11EdgeS003G013082F04AtanReduced - (q11EdgeS003G013082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G013082F04AtanReduced * ((q11EdgeS003G013082F04AtanIndex : Rat) / 4)) = q11EdgeS003G013082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G013082F04AtanReduced = N3.frac (330787242475000000000) (8705608224102725117989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G013082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G013082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G013082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G013082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8705608224102725117989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8705608224102725117989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((330787242475000000000 : Int) * 1 - (0 : Int) * 8705608224102725117989) * (8705608224102725117989 : Int) = (330787242475000000000 : Int) * 8705608224102725117989 * 1 := rfl
  have hBridge16 : (q11EdgeS003G013082F04AtanReduced - ((q11EdgeS003G013082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (330787242475000000000) (8705608224102725117989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8705608224102725117989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (330787242475000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8705608224102725117989 * 1 := rfl
  have hBridge22 : (q11EdgeS003G013082F04AtanReduced * ((q11EdgeS003G013082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G013082F04AtanReduced * ((q11EdgeS003G013082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8705608224102725117989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8705608224102725117989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (330787242475000000000 : Int) * 1 * (8705608224102725117989 : Int) = (330787242475000000000 : Int) * 8705608224102725117989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G013082F04AtanReduced - ((q11EdgeS003G013082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082F04AtanReduced * ((q11EdgeS003G013082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (330787242475000000000) (8705608224102725117989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G013082F04AtanRatio = N3.frac (330787242475000000000) (8705608224102725117989) := rfl
  have hInt35 : (8705608224102725117989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8705608224102725117989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (330787242475000000000 : Int) * 8705608224102725117989 = (330787242475000000000 : Int) * 8705608224102725117989 := rfl
  have hBridge38 : ((q11EdgeS003G013082F04AtanReduced - ((q11EdgeS003G013082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082F04AtanReduced * ((q11EdgeS003G013082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G013082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G013082F04AtanDown_exact : rdn q11EdgeS003G013082F04AtanRatio = q11EdgeS003G013082F04AtanDown := by
  have hBridge1 : q11EdgeS003G013082F04AtanRatio = N3.frac (330787242475000000000) (8705608224102725117989) := rfl
  have hInt2 : 0 < (8705608224102725117989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41778174489 : Int) * 8705608224102725117989 ≤ (330787242475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1784591545852445217379 rfl
  have hInt4 : (330787242475000000000 : Int) * 1099511627776 < ((41778174489 : Int)+1) * 8705608224102725117989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6921016678250279900609 rfl
  have hBridge5 : (rdn q11EdgeS003G013082F04AtanRatio) = N3.frac (41778174489) 1099511627776 := root129_rdn_cert (41778174489 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082F04AtanDown = N3.frac (41778174489) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41778174489 : Int) * 1099511627776 = (41778174489 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G013082F04AtanRatio) = q11EdgeS003G013082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G013082F04AtanUp_exact : rup q11EdgeS003G013082F04AtanRatio = q11EdgeS003G013082F04AtanUp := by
  have hBridge1 : q11EdgeS003G013082F04AtanRatio = N3.frac (330787242475000000000) (8705608224102725117989) := rfl
  have hInt2 : 0 < (8705608224102725117989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41778174490 : Int)-1) * 8705608224102725117989 < (330787242475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1784591545852445217378 rfl
  have hInt4 : (330787242475000000000 : Int) * 1099511627776 ≤ (41778174490 : Int) * 8705608224102725117989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6921016678250279900610 rfl
  have hBridge5 : (rup q11EdgeS003G013082F04AtanRatio) = N3.frac (41778174490) 1099511627776 := root129_rup_cert (41778174490 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082F04AtanUp = N3.frac (20889087245) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41778174490 : Int) * 549755813888 = (20889087245 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G013082F04AtanRatio) = q11EdgeS003G013082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G013082F04AtanH0 : Rat := ((993688166608541357179407306961932061753003977790568454344387546738719687356187891795872715503570148121311700393865009662797 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G013082F04AtanH1 : Rat := ((821643365707727490595291772558606448540548355224136670972855574625547237150869117710012988937184809 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G013082F04AtanH2 : Rat := ((135907080303010642391513325072365910057541441915186979946971879357622756077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G013082F04AtanH3 : Rat := ((16058486443823427917744781086297667651268838052135 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G013082F04AtanH4 : Rat := ((13282475272988220948067847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G013082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082F04AtanP1 : Rat := ((1745415863633330411121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G013082F04AtanP2 : Rat := ((3046476537022884661582917434496694880476641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G013082F04AtanP3 : Rat := ((5317368475906475920009394700095468718875208558724150000967124561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G013082F04AtanP4 : Rat := ((9281019290630947538139610196140595371938898237504929462070868341610092688823346642881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G013082F04AtanP5 : Rat := ((16199238300554214874746902932796078693462944764911617751445329711108207162801975508927699872381918897879601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G013082F04AtanP6 : Rat := ((28274407508563958586630852757796328251015759348357098759505859220785544349336348583954517604738630204779072578631629916489442721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G013082F04AtanH6_exact : hsum (-q11EdgeS003G013082F04AtanDown ^ 2) 6 0 = q11EdgeS003G013082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G013082F04AtanDown = N3.frac (41778174489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41778174489 : Int) * (41778174489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1745415863633330411121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F04AtanDown ^ 2) = (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) := pow_two q11EdgeS003G013082F04AtanDown
  have hBridge8 : (q11EdgeS003G013082F04AtanDown ^ 2) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F04AtanDown ^ 2)) = N3.frac (-1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G013082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G013082F04AtanH5_exact : hsum (-q11EdgeS003G013082F04AtanDown ^ 2) 5 1 = q11EdgeS003G013082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G013082F04AtanDown = N3.frac (41778174489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41778174489 : Int) * (41778174489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1745415863633330411121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F04AtanDown ^ 2) = (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) := pow_two q11EdgeS003G013082F04AtanDown
  have hBridge8 : (q11EdgeS003G013082F04AtanDown ^ 2) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F04AtanDown ^ 2)) = N3.frac (-1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1745415863633330411121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F04AtanDown ^ 2)) * q11EdgeS003G013082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082F04AtanDown ^ 2)) * q11EdgeS003G013082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082F04AtanDown ^ 2)) * q11EdgeS003G013082F04AtanH6)) = q11EdgeS003G013082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F04AtanDown ^ 2) 5 0 q11EdgeS003G013082F04AtanH6 q11EdgeS003G013082F04AtanH5 q11EdgeS003G013082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bc0facd74da6b2be : q11EdgeS003G013082F04AtanH4 = N3.frac (13282475272988220948067847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G013082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F04AtanH4_exact : hsum (-q11EdgeS003G013082F04AtanDown ^ 2) 4 2 = q11EdgeS003G013082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G013082F04AtanDown = N3.frac (41778174489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41778174489 : Int) * (41778174489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1745415863633330411121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F04AtanDown ^ 2) = (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) := pow_two q11EdgeS003G013082F04AtanDown
  have hBridge8 : (q11EdgeS003G013082F04AtanDown ^ 2) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F04AtanDown ^ 2)) = N3.frac (-1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F04AtanH4 = N3.frac (13282475272988220948067847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc0facd74da6b2be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1745415863633330411121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1745415863633330411121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F04AtanDown ^ 2)) * q11EdgeS003G013082F04AtanH5) = N3.frac (-1745415863633330411121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1745415863633330411121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13282475272988220948067847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082F04AtanDown ^ 2)) * q11EdgeS003G013082F04AtanH5)) = N3.frac (13282475272988220948067847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13282475272988220948067847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13282475272988220948067847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082F04AtanDown ^ 2)) * q11EdgeS003G013082F04AtanH5)) = q11EdgeS003G013082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F04AtanDown ^ 2) 4 1 q11EdgeS003G013082F04AtanH5 q11EdgeS003G013082F04AtanH4 q11EdgeS003G013082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_47c5dae90256bbee : q11EdgeS003G013082F04AtanH3 = N3.frac (16058486443823427917744781086297667651268838052135) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G013082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F04AtanH3_exact : hsum (-q11EdgeS003G013082F04AtanDown ^ 2) 3 3 = q11EdgeS003G013082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G013082F04AtanDown = N3.frac (41778174489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41778174489 : Int) * (41778174489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1745415863633330411121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F04AtanDown ^ 2) = (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) := pow_two q11EdgeS003G013082F04AtanDown
  have hBridge8 : (q11EdgeS003G013082F04AtanDown ^ 2) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F04AtanDown ^ 2)) = N3.frac (-1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F04AtanH3 = N3.frac (16058486443823427917744781086297667651268838052135) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_47c5dae90256bbee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F04AtanH4 = N3.frac (13282475272988220948067847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc0facd74da6b2be
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1745415863633330411121 : Int) * (13282475272988220948067847 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2575938116643454642250296225920794992345702943 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F04AtanDown ^ 2)) * q11EdgeS003G013082F04AtanH4) = N3.frac (-2575938116643454642250296225920794992345702943) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2575938116643454642250296225920794992345702943 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16058486443823427917744781086297667651268838052135 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082F04AtanDown ^ 2)) * q11EdgeS003G013082F04AtanH4)) = N3.frac (16058486443823427917744781086297667651268838052135) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16058486443823427917744781086297667651268838052135 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16058486443823427917744781086297667651268838052135 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082F04AtanDown ^ 2)) * q11EdgeS003G013082F04AtanH4)) = q11EdgeS003G013082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F04AtanDown ^ 2) 3 2 q11EdgeS003G013082F04AtanH4 q11EdgeS003G013082F04AtanH3 q11EdgeS003G013082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_26ef73c428055001 : q11EdgeS003G013082F04AtanH2 = N3.frac (135907080303010642391513325072365910057541441915186979946971879357622756077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G013082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F04AtanH2_exact : hsum (-q11EdgeS003G013082F04AtanDown ^ 2) 2 4 = q11EdgeS003G013082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G013082F04AtanDown = N3.frac (41778174489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41778174489 : Int) * (41778174489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1745415863633330411121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F04AtanDown ^ 2) = (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) := pow_two q11EdgeS003G013082F04AtanDown
  have hBridge8 : (q11EdgeS003G013082F04AtanDown ^ 2) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F04AtanDown ^ 2)) = N3.frac (-1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F04AtanH2 = N3.frac (135907080303010642391513325072365910057541441915186979946971879357622756077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_26ef73c428055001
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F04AtanH3 = N3.frac (16058486443823427917744781086297667651268838052135) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_47c5dae90256bbee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1745415863633330411121 : Int) * (16058486443823427917744781086297667651268838052135 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-28028736984990197280116496967763132234963628847135965678359628381793335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F04AtanDown ^ 2)) * q11EdgeS003G013082F04AtanH3) = N3.frac (-28028736984990197280116496967763132234963628847135965678359628381793335) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-28028736984990197280116496967763132234963628847135965678359628381793335 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135907080303010642391513325072365910057541441915186979946971879357622756077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082F04AtanDown ^ 2)) * q11EdgeS003G013082F04AtanH3)) = N3.frac (135907080303010642391513325072365910057541441915186979946971879357622756077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135907080303010642391513325072365910057541441915186979946971879357622756077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135907080303010642391513325072365910057541441915186979946971879357622756077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082F04AtanDown ^ 2)) * q11EdgeS003G013082F04AtanH3)) = q11EdgeS003G013082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F04AtanDown ^ 2) 2 3 q11EdgeS003G013082F04AtanH3 q11EdgeS003G013082F04AtanH2 q11EdgeS003G013082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7e5e1c6dbfbf0de6 : q11EdgeS003G013082F04AtanH1 = N3.frac (821643365707727490595291772558606448540548355224136670972855574625547237150869117710012988937184809) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G013082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F04AtanH1_exact : hsum (-q11EdgeS003G013082F04AtanDown ^ 2) 1 5 = q11EdgeS003G013082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G013082F04AtanDown = N3.frac (41778174489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41778174489 : Int) * (41778174489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1745415863633330411121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F04AtanDown ^ 2) = (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) := pow_two q11EdgeS003G013082F04AtanDown
  have hBridge8 : (q11EdgeS003G013082F04AtanDown ^ 2) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F04AtanDown ^ 2)) = N3.frac (-1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F04AtanH1 = N3.frac (821643365707727490595291772558606448540548355224136670972855574625547237150869117710012988937184809) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7e5e1c6dbfbf0de6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F04AtanH2 = N3.frac (135907080303010642391513325072365910057541441915186979946971879357622756077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_26ef73c428055001
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1745415863633330411121 : Int) * (135907080303010642391513325072365910057541441915186979946971879357622756077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-237214373940963708930528105557038527164295294391548485585148128669119091559164682942471511132317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F04AtanDown ^ 2)) * q11EdgeS003G013082F04AtanH2) = N3.frac (-237214373940963708930528105557038527164295294391548485585148128669119091559164682942471511132317) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-237214373940963708930528105557038527164295294391548485585148128669119091559164682942471511132317 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821643365707727490595291772558606448540548355224136670972855574625547237150869117710012988937184809 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082F04AtanDown ^ 2)) * q11EdgeS003G013082F04AtanH2)) = N3.frac (821643365707727490595291772558606448540548355224136670972855574625547237150869117710012988937184809) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821643365707727490595291772558606448540548355224136670972855574625547237150869117710012988937184809 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821643365707727490595291772558606448540548355224136670972855574625547237150869117710012988937184809 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082F04AtanDown ^ 2)) * q11EdgeS003G013082F04AtanH2)) = q11EdgeS003G013082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F04AtanDown ^ 2) 1 4 q11EdgeS003G013082F04AtanH2 q11EdgeS003G013082F04AtanH1 q11EdgeS003G013082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_54ccf785616e87c5 : q11EdgeS003G013082F04AtanH0 = N3.frac (993688166608541357179407306961932061753003977790568454344387546738719687356187891795872715503570148121311700393865009662797) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G013082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F04AtanH0_exact : hsum (-q11EdgeS003G013082F04AtanDown ^ 2) 0 6 = q11EdgeS003G013082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G013082F04AtanDown = N3.frac (41778174489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41778174489 : Int) * (41778174489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1745415863633330411121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F04AtanDown ^ 2) = (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) := pow_two q11EdgeS003G013082F04AtanDown
  have hBridge8 : (q11EdgeS003G013082F04AtanDown ^ 2) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F04AtanDown ^ 2)) = N3.frac (-1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F04AtanH0 = N3.frac (993688166608541357179407306961932061753003977790568454344387546738719687356187891795872715503570148121311700393865009662797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54ccf785616e87c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F04AtanH1 = N3.frac (821643365707727490595291772558606448540548355224136670972855574625547237150869117710012988937184809) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7e5e1c6dbfbf0de6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1745415863633330411121 : Int) * (821643365707727490595291772558606448540548355224136670972855574625547237150869117710012988937184809 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-478036454918449838121574259227509863932752448682598095416305529429647120295968136540745509282916981511020815642775286963 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F04AtanDown ^ 2)) * q11EdgeS003G013082F04AtanH1) = N3.frac (-478036454918449838121574259227509863932752448682598095416305529429647120295968136540745509282916981511020815642775286963) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-478036454918449838121574259227509863932752448682598095416305529429647120295968136540745509282916981511020815642775286963 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993688166608541357179407306961932061753003977790568454344387546738719687356187891795872715503570148121311700393865009662797 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082F04AtanDown ^ 2)) * q11EdgeS003G013082F04AtanH1)) = N3.frac (993688166608541357179407306961932061753003977790568454344387546738719687356187891795872715503570148121311700393865009662797) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993688166608541357179407306961932061753003977790568454344387546738719687356187891795872715503570148121311700393865009662797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993688166608541357179407306961932061753003977790568454344387546738719687356187891795872715503570148121311700393865009662797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082F04AtanDown ^ 2)) * q11EdgeS003G013082F04AtanH1)) = q11EdgeS003G013082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F04AtanDown ^ 2) 0 5 q11EdgeS003G013082F04AtanH1 q11EdgeS003G013082F04AtanH0 q11EdgeS003G013082F04AtanH1_exact hBridge33
theorem q11EdgeS003G013082F04AtanP0_exact : (q11EdgeS003G013082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G013082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G013082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3380a7d8f900deba : q11EdgeS003G013082F04AtanP1 = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G013082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F04AtanP1_exact : (q11EdgeS003G013082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G013082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G013082F04AtanP1 = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3380a7d8f900deba
  have hBridge2 : q11EdgeS003G013082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082F04AtanDown = N3.frac (41778174489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41778174489 : Int) * (41778174489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1745415863633330411121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F04AtanDown ^ 2) = (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) := pow_two q11EdgeS003G013082F04AtanDown
  have hBridge10 : (q11EdgeS003G013082F04AtanDown ^ 2) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1745415863633330411121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1745415863633330411121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F04AtanP0 * (q11EdgeS003G013082F04AtanDown ^ 2)) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1745415863633330411121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1745415863633330411121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F04AtanP0 * (q11EdgeS003G013082F04AtanDown ^ 2)) = q11EdgeS003G013082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F04AtanDown ^ 2) 0 q11EdgeS003G013082F04AtanP0 q11EdgeS003G013082F04AtanP1 q11EdgeS003G013082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8c8a2b082910a76e : q11EdgeS003G013082F04AtanP2 = N3.frac (3046476537022884661582917434496694880476641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G013082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F04AtanP2_exact : (q11EdgeS003G013082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G013082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G013082F04AtanP2 = N3.frac (3046476537022884661582917434496694880476641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c8a2b082910a76e
  have hBridge2 : q11EdgeS003G013082F04AtanP1 = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3380a7d8f900deba
  have hBridge3 : q11EdgeS003G013082F04AtanDown = N3.frac (41778174489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41778174489 : Int) * (41778174489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1745415863633330411121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F04AtanDown ^ 2) = (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) := pow_two q11EdgeS003G013082F04AtanDown
  have hBridge10 : (q11EdgeS003G013082F04AtanDown ^ 2) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1745415863633330411121 : Int) * (1745415863633330411121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3046476537022884661582917434496694880476641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F04AtanP1 * (q11EdgeS003G013082F04AtanDown ^ 2)) = N3.frac (3046476537022884661582917434496694880476641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3046476537022884661582917434496694880476641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3046476537022884661582917434496694880476641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F04AtanP1 * (q11EdgeS003G013082F04AtanDown ^ 2)) = q11EdgeS003G013082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F04AtanDown ^ 2) 1 q11EdgeS003G013082F04AtanP1 q11EdgeS003G013082F04AtanP2 q11EdgeS003G013082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5f84b966baaea10b : q11EdgeS003G013082F04AtanP3 = N3.frac (5317368475906475920009394700095468718875208558724150000967124561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G013082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F04AtanP3_exact : (q11EdgeS003G013082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G013082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G013082F04AtanP3 = N3.frac (5317368475906475920009394700095468718875208558724150000967124561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5f84b966baaea10b
  have hBridge2 : q11EdgeS003G013082F04AtanP2 = N3.frac (3046476537022884661582917434496694880476641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c8a2b082910a76e
  have hBridge3 : q11EdgeS003G013082F04AtanDown = N3.frac (41778174489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41778174489 : Int) * (41778174489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1745415863633330411121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F04AtanDown ^ 2) = (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) := pow_two q11EdgeS003G013082F04AtanDown
  have hBridge10 : (q11EdgeS003G013082F04AtanDown ^ 2) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3046476537022884661582917434496694880476641 : Int) * (1745415863633330411121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5317368475906475920009394700095468718875208558724150000967124561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F04AtanP2 * (q11EdgeS003G013082F04AtanDown ^ 2)) = N3.frac (5317368475906475920009394700095468718875208558724150000967124561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5317368475906475920009394700095468718875208558724150000967124561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5317368475906475920009394700095468718875208558724150000967124561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F04AtanP2 * (q11EdgeS003G013082F04AtanDown ^ 2)) = q11EdgeS003G013082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F04AtanDown ^ 2) 2 q11EdgeS003G013082F04AtanP2 q11EdgeS003G013082F04AtanP3 q11EdgeS003G013082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e7057614b8d64255 : q11EdgeS003G013082F04AtanP4 = N3.frac (9281019290630947538139610196140595371938898237504929462070868341610092688823346642881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G013082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F04AtanP4_exact : (q11EdgeS003G013082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G013082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G013082F04AtanP4 = N3.frac (9281019290630947538139610196140595371938898237504929462070868341610092688823346642881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e7057614b8d64255
  have hBridge2 : q11EdgeS003G013082F04AtanP3 = N3.frac (5317368475906475920009394700095468718875208558724150000967124561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5f84b966baaea10b
  have hBridge3 : q11EdgeS003G013082F04AtanDown = N3.frac (41778174489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41778174489 : Int) * (41778174489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1745415863633330411121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F04AtanDown ^ 2) = (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) := pow_two q11EdgeS003G013082F04AtanDown
  have hBridge10 : (q11EdgeS003G013082F04AtanDown ^ 2) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5317368475906475920009394700095468718875208558724150000967124561 : Int) * (1745415863633330411121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9281019290630947538139610196140595371938898237504929462070868341610092688823346642881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F04AtanP3 * (q11EdgeS003G013082F04AtanDown ^ 2)) = N3.frac (9281019290630947538139610196140595371938898237504929462070868341610092688823346642881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9281019290630947538139610196140595371938898237504929462070868341610092688823346642881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9281019290630947538139610196140595371938898237504929462070868341610092688823346642881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F04AtanP3 * (q11EdgeS003G013082F04AtanDown ^ 2)) = q11EdgeS003G013082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F04AtanDown ^ 2) 3 q11EdgeS003G013082F04AtanP3 q11EdgeS003G013082F04AtanP4 q11EdgeS003G013082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bc34c406833e3f0b : q11EdgeS003G013082F04AtanP5 = N3.frac (16199238300554214874746902932796078693462944764911617751445329711108207162801975508927699872381918897879601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G013082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F04AtanP5_exact : (q11EdgeS003G013082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G013082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G013082F04AtanP5 = N3.frac (16199238300554214874746902932796078693462944764911617751445329711108207162801975508927699872381918897879601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bc34c406833e3f0b
  have hBridge2 : q11EdgeS003G013082F04AtanP4 = N3.frac (9281019290630947538139610196140595371938898237504929462070868341610092688823346642881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e7057614b8d64255
  have hBridge3 : q11EdgeS003G013082F04AtanDown = N3.frac (41778174489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41778174489 : Int) * (41778174489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1745415863633330411121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F04AtanDown ^ 2) = (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) := pow_two q11EdgeS003G013082F04AtanDown
  have hBridge10 : (q11EdgeS003G013082F04AtanDown ^ 2) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9281019290630947538139610196140595371938898237504929462070868341610092688823346642881 : Int) * (1745415863633330411121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (16199238300554214874746902932796078693462944764911617751445329711108207162801975508927699872381918897879601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F04AtanP4 * (q11EdgeS003G013082F04AtanDown ^ 2)) = N3.frac (16199238300554214874746902932796078693462944764911617751445329711108207162801975508927699872381918897879601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16199238300554214874746902932796078693462944764911617751445329711108207162801975508927699872381918897879601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (16199238300554214874746902932796078693462944764911617751445329711108207162801975508927699872381918897879601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F04AtanP4 * (q11EdgeS003G013082F04AtanDown ^ 2)) = q11EdgeS003G013082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F04AtanDown ^ 2) 4 q11EdgeS003G013082F04AtanP4 q11EdgeS003G013082F04AtanP5 q11EdgeS003G013082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b84680f1bcb76be4 : q11EdgeS003G013082F04AtanP6 = N3.frac (28274407508563958586630852757796328251015759348357098759505859220785544349336348583954517604738630204779072578631629916489442721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G013082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F04AtanP6_exact : (q11EdgeS003G013082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G013082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G013082F04AtanP6 = N3.frac (28274407508563958586630852757796328251015759348357098759505859220785544349336348583954517604738630204779072578631629916489442721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b84680f1bcb76be4
  have hBridge2 : q11EdgeS003G013082F04AtanP5 = N3.frac (16199238300554214874746902932796078693462944764911617751445329711108207162801975508927699872381918897879601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bc34c406833e3f0b
  have hBridge3 : q11EdgeS003G013082F04AtanDown = N3.frac (41778174489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41778174489 : Int) * (41778174489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1745415863633330411121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F04AtanDown ^ 2) = (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanDown) := pow_two q11EdgeS003G013082F04AtanDown
  have hBridge10 : (q11EdgeS003G013082F04AtanDown ^ 2) = N3.frac (1745415863633330411121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16199238300554214874746902932796078693462944764911617751445329711108207162801975508927699872381918897879601 : Int) * (1745415863633330411121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (28274407508563958586630852757796328251015759348357098759505859220785544349336348583954517604738630204779072578631629916489442721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F04AtanP5 * (q11EdgeS003G013082F04AtanDown ^ 2)) = N3.frac (28274407508563958586630852757796328251015759348357098759505859220785544349336348583954517604738630204779072578631629916489442721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28274407508563958586630852757796328251015759348357098759505859220785544349336348583954517604738630204779072578631629916489442721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (28274407508563958586630852757796328251015759348357098759505859220785544349336348583954517604738630204779072578631629916489442721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F04AtanP5 * (q11EdgeS003G013082F04AtanDown ^ 2)) = q11EdgeS003G013082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F04AtanDown ^ 2) 5 q11EdgeS003G013082F04AtanP5 q11EdgeS003G013082F04AtanP6 q11EdgeS003G013082F04AtanP5_exact hBridge19
def q11EdgeS003G013082F04AtanSeries : QI := ⟨((652443010352037642943336936539193027857290288511338786880834982497976830044742960998498276195757187150632215248496101454278312088916896680426185545669053572039 : Rat) / (5005 * 2 ^ 520)), ((652443010367661995347233388115983076202006949514093550316604733977288682369127696688054199680534214914211517204707511213802492068472517577988719383344923221049 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G013082F04AtanShifted : QI := ⟨((652443010352037642943336936539193027857290288511338786880834982497976830044742960998498276195757187150632215248496101454278312088916896680426185545669053572039 : Rat) / (5005 * 2 ^ 520)), ((652443010367661995347233388115983076202006949514093550316604733977288682369127696688054199680534214914211517204707511213802492068472517577988719383344923221049 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G013082F04AtanPositive : QI := ⟨((502252814460993835301522689451179573987143425151799511953540271767372690644458406089496036328270727497730324512339444610423581165065315582559572799708847740411858944215874923 : Rat) / (95462799072265625 * 2 ^ 520)), ((502252814461291846175122547397559699078761537615774668662579074117843328180687214677955337944310770358062104554224589032548016591316565375302340566900206767410661749715763861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G013082F04AtanValue : QI := ⟨((421337685093 : Rat) / 274877906944), ((842675370187 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4fbf1fbea069ea5b : q11EdgeS003G013082F04AtanSeries.lo = N3.frac (652443010352037642943336936539193027857290288511338786880834982497976830044742960998498276195757187150632215248496101454278312088916896680426185545669053572039) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_358eff9a075310ad : q11EdgeS003G013082F04AtanSeries.hi = N3.frac (652443010367661995347233388115983076202006949514093550316604733977288682369127696688054199680534214914211517204707511213802492068472517577988719383344923221049) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F04AtanSeries_exact : atser q11EdgeS003G013082F04AtanRatio = q11EdgeS003G013082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G013082F04AtanRatio q11EdgeS003G013082F04AtanDown q11EdgeS003G013082F04AtanUp q11EdgeS003G013082F04AtanH0 q11EdgeS003G013082F04AtanP6 q11EdgeS003G013082F04AtanSeries
    q11EdgeS003G013082F04AtanDown_exact q11EdgeS003G013082F04AtanUp_exact q11EdgeS003G013082F04AtanH0_exact q11EdgeS003G013082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F04AtanDown = N3.frac (41778174489) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G013082F04AtanUp = N3.frac (20889087245) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G013082F04AtanH0 = N3.frac (993688166608541357179407306961932061753003977790568454344387546738719687356187891795872715503570148121311700393865009662797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54ccf785616e87c5
  have hBridge7 : q11EdgeS003G013082F04AtanP6 = N3.frac (28274407508563958586630852757796328251015759348357098759505859220785544349336348583954517604738630204779072578631629916489442721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b84680f1bcb76be4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (41778174489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41778174489 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G013082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (41778174489 : Int) * (993688166608541357179407306961932061753003977790568454344387546738719687356187891795872715503570148121311700393865009662797 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (41514477612226144178014151347857182156480523404045449584098853025488873990826344837317021878342409150663735758612182398804004117785733 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanH0) = N3.frac (41514477612226144178014151347857182156480523404045449584098853025488873990826344837317021878342409150663735758612182398804004117785733) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (41778174489 : Int) * (28274407508563958586630852757796328251015759348357098759505859220785544349336348583954517604738630204779072578631629916489442721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1181253130465876823648833589146081856794456585544495807456441233943848047475421942490579902130592825934105895885667407505568436324308944569 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanP6) = N3.frac (1181253130465876823648833589146081856794456585544495807456441233943848047475421942490579902130592825934105895885667407505568436324308944569) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1181253130465876823648833589146081856794456585544495807456441233943848047475421942490579902130592825934105895885667407505568436324308944569 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1181253130465876823648833589146081856794456585544495807456441233943848047475421942490579902130592825934105895885667407505568436324308944569 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanP6) / (13 : Rat)) = N3.frac (1181253130465876823648833589146081856794456585544495807456441233943848047475421942490579902130592825934105895885667407505568436324308944569) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((41514477612226144178014151347857182156480523404045449584098853025488873990826344837317021878342409150663735758612182398804004117785733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1181253130465876823648833589146081856794456585544495807456441233943848047475421942490579902130592825934105895885667407505568436324308944569 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (652443010352037642943336936539193027857290288511338786880834982497976830044742960998498276195757187150632215248496101454278312088916896680426185545669053572039 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanH0) - ((q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanP6) / (13 : Rat))) = N3.frac (652443010352037642943336936539193027857290288511338786880834982497976830044742960998498276195757187150632215248496101454278312088916896680426185545669053572039) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((41514477612226144178014151347857182156480523404045449584098853025488873990826344837317021878342409150663735758612182398804004117785733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1181253130465876823648833589146081856794456585544495807456441233943848047475421942490579902130592825934105895885667407505568436324308944569 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (652443010352037643852901846997918182066892152153821816612566553367238601786202711135261272751832082868378739889052577423539851920880800459713881515386940890169 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanH0) + ((q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanP6) / (13 : Rat))) = N3.frac (652443010352037643852901846997918182066892152153821816612566553367238601786202711135261272751832082868378739889052577423539851920880800459713881515386940890169) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20889087245 : Int) * 1099511627776 - (41778174489 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G013082F04AtanUp - q11EdgeS003G013082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((652443010352037643852901846997918182066892152153821816612566553367238601786202711135261272751832082868378739889052577423539851920880800459713881515386940890169 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (652443010367661995347233388115983076202006949514093550316604733977288682369127696688054199680534214914211517204707511213802492068472517577988719383344923221049 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanH0) + ((q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G013082F04AtanUp - q11EdgeS003G013082F04AtanDown)) = N3.frac (652443010367661995347233388115983076202006949514093550316604733977288682369127696688054199680534214914211517204707511213802492068472517577988719383344923221049) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G013082F04AtanSeries.lo = N3.frac (652443010352037642943336936539193027857290288511338786880834982497976830044742960998498276195757187150632215248496101454278312088916896680426185545669053572039) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fbf1fbea069ea5b
  have hBridge52 : q11EdgeS003G013082F04AtanSeries.hi = N3.frac (652443010367661995347233388115983076202006949514093550316604733977288682369127696688054199680534214914211517204707511213802492068472517577988719383344923221049) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_358eff9a075310ad
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (652443010352037642943336936539193027857290288511338786880834982497976830044742960998498276195757187150632215248496101454278312088916896680426185545669053572039 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (652443010352037642943336936539193027857290288511338786880834982497976830044742960998498276195757187150632215248496101454278312088916896680426185545669053572039 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanH0) - ((q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanP6) / (13 : Rat))) = q11EdgeS003G013082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (652443010367661995347233388115983076202006949514093550316604733977288682369127696688054199680534214914211517204707511213802492068472517577988719383344923221049 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (652443010367661995347233388115983076202006949514093550316604733977288682369127696688054199680534214914211517204707511213802492068472517577988719383344923221049 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanH0) + ((q11EdgeS003G013082F04AtanDown * q11EdgeS003G013082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G013082F04AtanUp - q11EdgeS003G013082F04AtanDown)) = q11EdgeS003G013082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d9a07592697126b7 : q11EdgeS003G013082F04AtanShifted.lo = N3.frac (652443010352037642943336936539193027857290288511338786880834982497976830044742960998498276195757187150632215248496101454278312088916896680426185545669053572039) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7979fa83dcf61cb : q11EdgeS003G013082F04AtanShifted.hi = N3.frac (652443010367661995347233388115983076202006949514093550316604733977288682369127696688054199680534214914211517204707511213802492068472517577988719383344923221049) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F04AtanShifted_exact : atanS q11EdgeS003G013082F04AtanReduced = q11EdgeS003G013082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G013082F04AtanReduced q11EdgeS003G013082F04AtanRatio q11EdgeS003G013082F04AtanIndex q11EdgeS003G013082F04AtanSeries q11EdgeS003G013082F04AtanShifted
    q11EdgeS003G013082F04AtanIndex_exact q11EdgeS003G013082F04AtanRatio_exact q11EdgeS003G013082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F04AtanSeries.lo = N3.frac (652443010352037642943336936539193027857290288511338786880834982497976830044742960998498276195757187150632215248496101454278312088916896680426185545669053572039) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fbf1fbea069ea5b
  have hBridge5 : q11EdgeS003G013082F04AtanSeries.hi = N3.frac (652443010367661995347233388115983076202006949514093550316604733977288682369127696688054199680534214914211517204707511213802492068472517577988719383344923221049) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_358eff9a075310ad
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (652443010352037642943336936539193027857290288511338786880834982497976830044742960998498276195757187150632215248496101454278312088916896680426185545669053572039 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (652443010352037642943336936539193027857290288511338786880834982497976830044742960998498276195757187150632215248496101454278312088916896680426185545669053572039 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G013082F04AtanSeries.lo) = N3.frac (652443010352037642943336936539193027857290288511338786880834982497976830044742960998498276195757187150632215248496101454278312088916896680426185545669053572039) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (652443010367661995347233388115983076202006949514093550316604733977288682369127696688054199680534214914211517204707511213802492068472517577988719383344923221049 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (652443010367661995347233388115983076202006949514093550316604733977288682369127696688054199680534214914211517204707511213802492068472517577988719383344923221049 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G013082F04AtanSeries.hi) = N3.frac (652443010367661995347233388115983076202006949514093550316604733977288682369127696688054199680534214914211517204707511213802492068472517577988719383344923221049) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G013082F04AtanShifted.lo = N3.frac (652443010352037642943336936539193027857290288511338786880834982497976830044742960998498276195757187150632215248496101454278312088916896680426185545669053572039) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9a07592697126b7
  have hBridge17 : q11EdgeS003G013082F04AtanShifted.hi = N3.frac (652443010367661995347233388115983076202006949514093550316604733977288682369127696688054199680534214914211517204707511213802492068472517577988719383344923221049) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7979fa83dcf61cb
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (652443010352037642943336936539193027857290288511338786880834982497976830044742960998498276195757187150632215248496101454278312088916896680426185545669053572039 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (652443010352037642943336936539193027857290288511338786880834982497976830044742960998498276195757187150632215248496101454278312088916896680426185545669053572039 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G013082F04AtanSeries.lo) = q11EdgeS003G013082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (652443010367661995347233388115983076202006949514093550316604733977288682369127696688054199680534214914211517204707511213802492068472517577988719383344923221049 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (652443010367661995347233388115983076202006949514093550316604733977288682369127696688054199680534214914211517204707511213802492068472517577988719383344923221049 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G013082F04AtanSeries.hi) = q11EdgeS003G013082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G013082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7b5628e272c0eeef : q11EdgeS003G013082F04AtanPositive.lo = N3.frac (502252814460993835301522689451179573987143425151799511953540271767372690644458406089496036328270727497730324512339444610423581165065315582559572799708847740411858944215874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_785a1ce13cfe1afd : q11EdgeS003G013082F04AtanPositive.hi = N3.frac (502252814461291846175122547397559699078761537615774668662579074117843328180687214677955337944310770358062104554224589032548016591316565375302340566900206767410661749715763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F04AtanPositive_exact : atanP q11EdgeS003G013082F04AtanMagnitude = q11EdgeS003G013082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G013082F04AtanMagnitude q11EdgeS003G013082F04AtanReduced q11EdgeS003G013082F04AtanShifted q11EdgeS003G013082F04AtanPositive
    q11EdgeS003G013082F04AtanReduced_exact q11EdgeS003G013082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F04AtanMagnitude = N3.frac (8705608224102725117989) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (1 : Int) * 330787242475000000000 < (8705608224102725117989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8374820981627725117988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G013082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G013082F04AtanShifted.lo = N3.frac (652443010352037642943336936539193027857290288511338786880834982497976830044742960998498276195757187150632215248496101454278312088916896680426185545669053572039) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9a07592697126b7
  have hBridge24 : q11EdgeS003G013082F04AtanShifted.hi = N3.frac (652443010367661995347233388115983076202006949514093550316604733977288682369127696688054199680534214914211517204707511213802492068472517577988719383344923221049) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7979fa83dcf61cb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (652443010367661995347233388115983076202006949514093550316604733977288682369127696688054199680534214914211517204707511213802492068472517577988719383344923221049 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (502252814460993835301522689451179573987143425151799511953540271767372690644458406089496036328270727497730324512339444610423581165065315582559572799708847740411858944215874923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082F04AtanShifted.hi) = N3.frac (502252814460993835301522689451179573987143425151799511953540271767372690644458406089496036328270727497730324512339444610423581165065315582559572799708847740411858944215874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (652443010352037642943336936539193027857290288511338786880834982497976830044742960998498276195757187150632215248496101454278312088916896680426185545669053572039 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (502252814461291846175122547397559699078761537615774668662579074117843328180687214677955337944310770358062104554224589032548016591316565375302340566900206767410661749715763861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082F04AtanShifted.lo) = N3.frac (502252814461291846175122547397559699078761537615774668662579074117843328180687214677955337944310770358062104554224589032548016591316565375302340566900206767410661749715763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G013082F04AtanPositive.lo = N3.frac (502252814460993835301522689451179573987143425151799511953540271767372690644458406089496036328270727497730324512339444610423581165065315582559572799708847740411858944215874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b5628e272c0eeef
  have hBridge46 : q11EdgeS003G013082F04AtanPositive.hi = N3.frac (502252814461291846175122547397559699078761537615774668662579074117843328180687214677955337944310770358062104554224589032548016591316565375302340566900206767410661749715763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_785a1ce13cfe1afd
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (502252814460993835301522689451179573987143425151799511953540271767372690644458406089496036328270727497730324512339444610423581165065315582559572799708847740411858944215874923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (502252814460993835301522689451179573987143425151799511953540271767372690644458406089496036328270727497730324512339444610423581165065315582559572799708847740411858944215874923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082F04AtanShifted.hi) = q11EdgeS003G013082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (502252814461291846175122547397559699078761537615774668662579074117843328180687214677955337944310770358062104554224589032548016591316565375302340566900206767410661749715763861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (502252814461291846175122547397559699078761537615774668662579074117843328180687214677955337944310770358062104554224589032548016591316565375302340566900206767410661749715763861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082F04AtanShifted.lo) = q11EdgeS003G013082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G013082F04AtanValue_exact : atanI q11EdgeS003G013082F04AtanArgument = q11EdgeS003G013082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G013082F04AtanArgument q11EdgeS003G013082F04AtanMagnitude q11EdgeS003G013082F04AtanPositive q11EdgeS003G013082F04AtanValue
    q11EdgeS003G013082F04AtanMagnitude_exact q11EdgeS003G013082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F04AtanArgument = N3.frac (8705608224102725117989) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (0 : Int) * 330787242475000000000 ≤ (8705608224102725117989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8705608224102725117989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G013082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082F04AtanPositive.lo = N3.frac (502252814460993835301522689451179573987143425151799511953540271767372690644458406089496036328270727497730324512339444610423581165065315582559572799708847740411858944215874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b5628e272c0eeef
  have hBridge10 : q11EdgeS003G013082F04AtanPositive.hi = N3.frac (502252814461291846175122547397559699078761537615774668662579074117843328180687214677955337944310770358062104554224589032548016591316565375302340566900206767410661749715763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_785a1ce13cfe1afd
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1685350740372 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (502252814460993835301522689451179573987143425151799511953540271767372690644458406089496036328270727497730324512339444610423581165065315582559572799708847740411858944215874923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 178807535179772170400784749647418441468847272881328299837354525814272336685914945192450464708385377852043538273173328419977963213198894363531450780646537208901416527748661248 rfl
  have hInt13 : (502252814460993835301522689451179573987143425151799511953540271767372690644458406089496036328270727497730324512339444610423581165065315582559572799708847740411858944215874923 : Int) * 1099511627776 < ((1685350740372 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 148858864670631630787535539005024233668038595927582485589922940132150656334192977751364871533437628278760218807995434688044684167044233481106734831050000391098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G013082F04AtanPositive.lo) = N3.frac (1685350740372) 1099511627776 := root129_rdn_cert (1685350740372 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1685350740374 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (502252814461291846175122547397559699078761537615774668662579074117843328180687214677955337944310770358062104554224589032548016591316565375302340566900206767410661749715763861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 178807556056095964719244327334507735361920116852358299121582577019272847147822630028970005026764864997964384394889428854467377005938985875009436626035204287319828135344603135 rfl
  have hInt17 : (502252814461291846175122547397559699078761537615774668662579074117843328180687214677955337944310770358062104554224589032548016591316565375302340566900206767410661749715763861 : Int) * 1099511627776 ≤ (1685350740374 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 148858843794307836469075961317934939774965751956552486305694888927150145872285292914845331215058141132839372686279334253555270374304141969628748985661333312680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G013082F04AtanPositive.hi) = N3.frac (1685350740374) 1099511627776 := root129_rup_cert (1685350740374 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G013082F04AtanValue.lo = N3.frac (421337685093) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G013082F04AtanValue.hi = N3.frac (842675370187) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1685350740372 : Int) * 274877906944 = (421337685093 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G013082F04AtanPositive.lo) = q11EdgeS003G013082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1685350740374 : Int) * 549755813888 = (842675370187 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G013082F04AtanPositive.hi) = q11EdgeS003G013082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G013082F04 : EV := ⟨⟨((7454778002581 : Rat) / 1099511627776), ((1863694500723 : Rat) / 274877906944)⟩, ⟨((1060083021361 : Rat) / 549755813888), ((2120166042767 : Rat) / 1099511627776)⟩, ⟨((421337685093 : Rat) / 274877906944), ((842675370187 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G013082F04AtU_exact : edge q11EdgeS003G013082F04U q11EdgeS003G013082Y = q11EdgeS003G013082F04 := by
  refine q11Edge082_exact q11EdgeS003G013082F04U q11EdgeS003G013082Y q11EdgeS003G013082F04LogArgument q11EdgeS003G013082F04AtanArgument q11EdgeS003G013082F04LogValue q11EdgeS003G013082F04AtanValue q11EdgeS003G013082F04
    q11EdgeS003G013082F04LogArgument_exact q11EdgeS003G013082F04AtanArgument_exact q11EdgeS003G013082F04LogValue_exact q11EdgeS003G013082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F04U = N3.frac (8705608224102725117989) (1266692313233418805000) := rfl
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
  have hInt18 : (0 : Int) * 1266692313233418805000 ≤ (8705608224102725117989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8705608224102725117989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G013082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (253338462646683761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253338462646683760 rfl
  have hInt22 : (0 : Int) * 253338462646683761 ≤ (66157448495000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66157448495000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G013082F04LogValue.lo = N3.frac (1060083021361) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G013082F04LogValue.hi = N3.frac (2120166042767) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1060083021361 : Int) * (549755813888 : Int) = (1060083021361 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F04LogValue.lo) = N3.frac (1060083021361) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2120166042767 : Int) * (1099511627776 : Int) = (2120166042767 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F04LogValue.hi) = N3.frac (2120166042767) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G013082F04AtanValue.lo = N3.frac (421337685093) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G013082F04AtanValue.hi = N3.frac (842675370187) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1060083021361 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (510327207473 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F04LogValue.lo) - (1 : Rat)) = N3.frac (510327207473) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (696371463607311588063539363840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8705608224102725117989 : Int) * (510327207473 : Int) * (696371463607311588063539363840000 : Int) = (4442708734360326480552660807531797 : Int) * 1266692313233418805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F04LogValue.lo) - (1 : Rat))) = N3.frac (4442708734360326480552660807531797) (696371463607311588063539363840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1088080411886424356349280256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (66157448495000000 : Int) * (421337685093 : Int) * (1088080411886424356349280256 : Int) = (435541034383479324766171875 : Int) * 253338462646683761 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G013082Y * q11EdgeS003G013082F04AtanValue.lo) = N3.frac (435541034383479324766171875) (1088080411886424356349280256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (696371463607311588063539363840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1088080411886424356349280256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (696371463607311588063539363840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4442708734360326480552660807531797 : Int) * 1088080411886424356349280256 + (435541034383479324766171875 : Int) * 696371463607311588063539363840000) * (696371463607311588063539363840000 : Int) = (4721454996365753248403010807531797 : Int) * 696371463607311588063539363840000 * 1088080411886424356349280256 := rfl
  have hBridge57 : ((q11EdgeS003G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F04AtanValue.lo)) = N3.frac (4721454996365753248403010807531797) (696371463607311588063539363840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2120166042767 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1020654414991 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F04LogValue.hi) - (1 : Rat)) = N3.frac (1020654414991) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8705608224102725117989 : Int) * (1020654414991 : Int) * (1392742927214623176127078727680000 : Int) = (8885417469112405331189944245373099 : Int) * 1266692313233418805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F04LogValue.hi) - (1 : Rat))) = N3.frac (8885417469112405331189944245373099) (1392742927214623176127078727680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2176160823772848712698560512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (66157448495000000 : Int) * (842675370187 : Int) * (2176160823772848712698560512 : Int) = (871082068767992359665078125 : Int) * 253338462646683761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G013082Y * q11EdgeS003G013082F04AtanValue.hi) = N3.frac (871082068767992359665078125) (2176160823772848712698560512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2176160823772848712698560512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((8885417469112405331189944245373099 : Int) * 2176160823772848712698560512 + (871082068767992359665078125 : Int) * 1392742927214623176127078727680000) * (1392742927214623176127078727680000 : Int) = (9442909993123920441375594245373099 : Int) * 1392742927214623176127078727680000 * 2176160823772848712698560512 := rfl
  have hBridge77 : ((q11EdgeS003G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F04AtanValue.hi)) = N3.frac (9442909993123920441375594245373099) (1392742927214623176127078727680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (696371463607311588063539363840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7454778002581 : Int) * 696371463607311588063539363840000 ≤ (4721454996365753248403010807531797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315705000347024968183742277353472 rfl
  have hInt80 : (4721454996365753248403010807531797 : Int) * 1099511627776 < ((7454778002581 : Int)+1) * 696371463607311588063539363840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380666463260286619879797086486527 rfl
  have hBridge81 : (rdn ((q11EdgeS003G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F04AtanValue.lo))) = N3.frac (7454778002581) 1099511627776 := root129_rdn_cert (7454778002581 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1392742927214623176127078727680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7454778002892 : Int)-1) * 1392742927214623176127078727680000 < (9442909993123920441375594245373099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344797519852703769234796208717823 rfl
  have hInt84 : (9442909993123920441375594245373099 : Int) * 1099511627776 ≤ (7454778002892 : Int) * 1392742927214623176127078727680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1047945407361919406892282518962176 rfl
  have hBridge85 : (rup ((q11EdgeS003G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F04AtanValue.hi))) = N3.frac (7454778002892) 1099511627776 := root129_rup_cert (7454778002892 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G013082F04.g.lo = N3.frac (7454778002581) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7454778002581 : Int) * 1099511627776 = (7454778002581 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F04AtanValue.lo))) = q11EdgeS003G013082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G013082F04.g.hi = N3.frac (1863694500723) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7454778002892 : Int) * 274877906944 = (1863694500723 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F04AtanValue.hi))) = q11EdgeS003G013082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G013082F04.l.lo = N3.frac (1060083021361) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1060083021361 : Int) * 549755813888 = (1060083021361 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F04LogValue.lo) = q11EdgeS003G013082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G013082F04.l.hi = N3.frac (2120166042767) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2120166042767 : Int) * 1099511627776 = (2120166042767 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F04LogValue.hi) = q11EdgeS003G013082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G013082F04.a.lo = N3.frac (421337685093) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (421337685093 : Int) * 274877906944 = (421337685093 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G013082F04AtanValue.lo = q11EdgeS003G013082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G013082F04.a.hi = N3.frac (842675370187) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (842675370187 : Int) * 549755813888 = (842675370187 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G013082F04AtanValue.hi = q11EdgeS003G013082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G013082F04_exact : edge (q11EdgeS003G013082X + frequencyEdge 4) q11EdgeS003G013082Y = q11EdgeS003G013082F04 := by
  rw [q11EdgeS003G013082F04U_exact]
  exact q11EdgeS003G013082F04AtU_exact

end Li2Lean.P0.Q11Data
end
