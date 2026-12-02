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
def q11EdgeS003G013082P01U : Rat := ((1265241598544904221807 : Rat) / 633346156616709402500)
def q11EdgeS003G013082P01LogArgument : Rat := ((1628191352634518192040397116115092254345249 : Rat) / 401127354101157395265194067131907006250000)
def q11EdgeS003G013082P01AtanArgument : Rat := ((1265241598544904221807 : Rat) / 165393621237500000000)
theorem q11EdgeS003G013082P01U_exact : q11EdgeS003G013082X - pinnedEdge 1 = q11EdgeS003G013082P01U := by
  have hBridge1 : q11EdgeS003G013082X = N3.frac (3005492814552340495489) (1266692313233418805000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (633346156616709402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3005492814552340495489 : Int) * 32 - (12 : Int) * 1266692313233418805000) * (633346156616709402500 : Int) = (1265241598544904221807 : Int) * 1266692313233418805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G013082X - pinnedEdge 1) = N3.frac (1265241598544904221807) (633346156616709402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G013082P01U = N3.frac (1265241598544904221807) (633346156616709402500) := rfl
  have hInt9 : (633346156616709402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (633346156616709402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1265241598544904221807 : Int) * 633346156616709402500 = (1265241598544904221807 : Int) * 633346156616709402500 := rfl
  have hBridge12 : (q11EdgeS003G013082X - pinnedEdge 1) = q11EdgeS003G013082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G013082P01LogArgument_exact : q11EdgeS003G013082P01U ^ 2 + q11EdgeS003G013082Y ^ 2 = q11EdgeS003G013082P01LogArgument := by
  have hBridge1 : q11EdgeS003G013082P01U = N3.frac (1265241598544904221807) (633346156616709402500) := rfl
  have hInt2 : (633346156616709402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (633346156616709402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (401127354101157395265194067131907006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1265241598544904221807 : Int) * (1265241598544904221807 : Int) * (401127354101157395265194067131907006250000 : Int) = (1600836302688464581008990866115092254345249 : Int) * 633346156616709402500 * 633346156616709402500 := rfl
  have hBridge6 : (q11EdgeS003G013082P01U * q11EdgeS003G013082P01U) = N3.frac (1600836302688464581008990866115092254345249) (401127354101157395265194067131907006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P01U ^ 2) = (q11EdgeS003G013082P01U * q11EdgeS003G013082P01U) := pow_two q11EdgeS003G013082P01U
  have hBridge8 : (q11EdgeS003G013082P01U ^ 2) = N3.frac (1600836302688464581008990866115092254345249) (401127354101157395265194067131907006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt10 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (66157448495000000 : Int) * (66157448495000000 : Int) * (64180376656185183242431050741105121 : Int) = (4376807991368577765025000000000000 : Int) * 253338462646683761 * 253338462646683761 := rfl
  have hBridge14 : (q11EdgeS003G013082Y * q11EdgeS003G013082Y) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G013082Y ^ 2) = (q11EdgeS003G013082Y * q11EdgeS003G013082Y) := pow_two q11EdgeS003G013082Y
  have hBridge16 : (q11EdgeS003G013082Y ^ 2) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := hBridge15.trans hBridge14
  have hInt17 : (401127354101157395265194067131907006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (401127354101157395265194067131907006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1600836302688464581008990866115092254345249 : Int) * 64180376656185183242431050741105121 + (4376807991368577765025000000000000 : Int) * 401127354101157395265194067131907006250000) * (401127354101157395265194067131907006250000 : Int) = (1628191352634518192040397116115092254345249 : Int) * 401127354101157395265194067131907006250000 * 64180376656185183242431050741105121 := rfl
  have hBridge21 : ((q11EdgeS003G013082P01U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = N3.frac (1628191352634518192040397116115092254345249) (401127354101157395265194067131907006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G013082P01LogArgument = N3.frac (1628191352634518192040397116115092254345249) (401127354101157395265194067131907006250000) := rfl
  have hInt23 : (401127354101157395265194067131907006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (401127354101157395265194067131907006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1628191352634518192040397116115092254345249 : Int) * 401127354101157395265194067131907006250000 = (1628191352634518192040397116115092254345249 : Int) * 401127354101157395265194067131907006250000 := rfl
  have hBridge26 : ((q11EdgeS003G013082P01U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = q11EdgeS003G013082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G013082P01AtanArgument_exact : q11EdgeS003G013082P01U / q11EdgeS003G013082Y = q11EdgeS003G013082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G013082P01U = N3.frac (1265241598544904221807) (633346156616709402500) := rfl
  have hBridge2 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt3 : (633346156616709402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (165393621237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (66157448495000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1265241598544904221807 : Int) * 253338462646683761 * (165393621237500000000 : Int) = (1265241598544904221807 : Int) * 633346156616709402500 * (66157448495000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G013082P01U / q11EdgeS003G013082Y) = N3.frac (1265241598544904221807) (165393621237500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G013082P01AtanArgument = N3.frac (1265241598544904221807) (165393621237500000000) := rfl
  have hInt10 : (165393621237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (165393621237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1265241598544904221807 : Int) * 165393621237500000000 = (1265241598544904221807 : Int) * 165393621237500000000 := rfl
  have hBridge13 : (q11EdgeS003G013082P01U / q11EdgeS003G013082Y) = q11EdgeS003G013082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G013082P01LogK : Int := 2
def q11EdgeS003G013082P01LogDown : Rat := ((1115739992649 : Rat) / 1099511627776)
def q11EdgeS003G013082P01LogUp : Rat := ((557869996325 : Rat) / 549755813888)
def q11EdgeS003G013082P01LogY : Rat := ((16228364873 : Rat) / 2215251620425)
theorem q11EdgeS003G013082P01LogK_exact : logRed q11EdgeS003G013082P01LogArgument = q11EdgeS003G013082P01LogK := by
  have hBridge1 : q11EdgeS003G013082P01LogArgument = N3.frac (1628191352634518192040397116115092254345249) (401127354101157395265194067131907006250000) := rfl
  have hInt2 : (401127354101157395265194067131907006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (162987651262176878522441931437956876217249 : Int) * 1628191352634518192040397116115092254345249 + (-661573142938449149472165587903113755121020 : Int) * 401127354101157395265194067131907006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G013082P01LogArgument.num = (1628191352634518192040397116115092254345249 : Int) ∧ q11EdgeS003G013082P01LogArgument.den = (401127354101157395265194067131907006250000 : Nat) := N3.canonical hInt2 (162987651262176878522441931437956876217249) (-661573142938449149472165587903113755121020) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1628191352634518192040397116115092254345249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1628191352634518192040397116115092254345249 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1628191352634518192040397116115092254345249 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 401127354101157395265194067131907006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (401127354101157395265194067131907006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 401127354101157395265194067131907006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (401127354101157395265194067131907006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1628191352634518192040397116115092254345249 : Int) * 1 * (1604509416404629581060776268527628025000000 : Int) = (1628191352634518192040397116115092254345249 : Int) * 401127354101157395265194067131907006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G013082P01LogArgument / pow2z (2 : Int)) = N3.frac (1628191352634518192040397116115092254345249) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1604509416404629581060776268527628025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1604509416404629581060776268527628024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1628191352634518192040397116115092254345249 : Int) * 3 ≤ (4 : Int) * 1604509416404629581060776268527628025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1533463607714963748121913725765235336964253 rfl
  have hBridge42 : (q11EdgeS003G013082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1604509416404629581060776268527628025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1604509416404629581060776268527628024999999 rfl
  have hInt45 : (2 : Int) * 1604509416404629581060776268527628025000000 ≤ (1628191352634518192040397116115092254345249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1675555225094295413999638811290020713035747 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G013082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G013082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G013082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1628191352634518192040397116115092254345249 : Int) - (Nat.log2 401127354101157395265194067131907006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G013082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G013082P01LogDown_exact : rdn (q11EdgeS003G013082P01LogArgument / pow2z q11EdgeS003G013082P01LogK) = q11EdgeS003G013082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G013082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G013082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P01LogArgument = N3.frac (1628191352634518192040397116115092254345249) (401127354101157395265194067131907006250000) := rfl
  have hInt10 : (401127354101157395265194067131907006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1628191352634518192040397116115092254345249 : Int) * 1 * (1604509416404629581060776268527628025000000 : Int) = (1628191352634518192040397116115092254345249 : Int) * 401127354101157395265194067131907006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P01LogArgument / pow2z q11EdgeS003G013082P01LogK) = N3.frac (1628191352634518192040397116115092254345249) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1604509416404629581060776268527628025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1115739992649 : Int) * 1604509416404629581060776268527628025000000 ≤ (1628191352634518192040397116115092254345249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1433634553503136419911823268647748857036224 rfl
  have hInt18 : (1628191352634518192040397116115092254345249 : Int) * 1099511627776 < ((1115739992649 : Int)+1) * 1604509416404629581060776268527628025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170874862901493161148952999879879167963775 rfl
  have hBridge19 : (rdn (q11EdgeS003G013082P01LogArgument / pow2z q11EdgeS003G013082P01LogK)) = N3.frac (1115739992649) 1099511627776 := root129_rdn_cert (1115739992649 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082P01LogDown = N3.frac (1115739992649) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1115739992649 : Int) * 1099511627776 = (1115739992649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G013082P01LogArgument / pow2z q11EdgeS003G013082P01LogK)) = q11EdgeS003G013082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082P01LogUp_exact : rup (q11EdgeS003G013082P01LogArgument / pow2z q11EdgeS003G013082P01LogK) = q11EdgeS003G013082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G013082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G013082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P01LogArgument = N3.frac (1628191352634518192040397116115092254345249) (401127354101157395265194067131907006250000) := rfl
  have hInt10 : (401127354101157395265194067131907006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1628191352634518192040397116115092254345249 : Int) * 1 * (1604509416404629581060776268527628025000000 : Int) = (1628191352634518192040397116115092254345249 : Int) * 401127354101157395265194067131907006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P01LogArgument / pow2z q11EdgeS003G013082P01LogK) = N3.frac (1628191352634518192040397116115092254345249) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1604509416404629581060776268527628025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1115739992650 : Int)-1) * 1604509416404629581060776268527628025000000 < (1628191352634518192040397116115092254345249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1433634553503136419911823268647748857036223 rfl
  have hInt18 : (1628191352634518192040397116115092254345249 : Int) * 1099511627776 ≤ (1115739992650 : Int) * 1604509416404629581060776268527628025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170874862901493161148952999879879167963776 rfl
  have hBridge19 : (rup (q11EdgeS003G013082P01LogArgument / pow2z q11EdgeS003G013082P01LogK)) = N3.frac (1115739992650) 1099511627776 := root129_rup_cert (1115739992650 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082P01LogUp = N3.frac (557869996325) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1115739992650 : Int) * 549755813888 = (557869996325 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G013082P01LogArgument / pow2z q11EdgeS003G013082P01LogK)) = q11EdgeS003G013082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082P01LogY_exact : logCoordinate q11EdgeS003G013082P01LogDown = q11EdgeS003G013082P01LogY := by
  have hBridge1 : q11EdgeS003G013082P01LogDown = N3.frac (1115739992649) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1115739992649 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (16228364873 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G013082P01LogDown - (1 : Rat)) = N3.frac (16228364873) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1115739992649 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2215251620425 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G013082P01LogDown + (1 : Rat)) = N3.frac (2215251620425) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16228364873 : Int) * 1099511627776 * (2215251620425 : Int) = (16228364873 : Int) * 1099511627776 * (2215251620425 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G013082P01LogDown - (1 : Rat)) / (q11EdgeS003G013082P01LogDown + (1 : Rat))) = N3.frac (16228364873) (2215251620425) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G013082P01LogDown = ((q11EdgeS003G013082P01LogDown - (1 : Rat)) / (q11EdgeS003G013082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G013082P01LogDown = N3.frac (16228364873) (2215251620425) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G013082P01LogY = N3.frac (16228364873) (2215251620425) := rfl
  have hInt23 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16228364873 : Int) * 2215251620425 = (16228364873 : Int) * 2215251620425 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G013082P01LogDown = q11EdgeS003G013082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G013082P01LogH0 : Rat := ((281756272332021062552132915012983790861885926695047522778967038904837861428368967232055490659011381693660045768923017066271716 : Rat) / 281751231967394093230426513188812988437822024659073963744862656148427366499509821239079183392566084376158036084270477294921875)
def q11EdgeS003G013082P01LogH1 : Rat := ((19138699682819321792113785000635142802359530640192387374201834519940116493034187596905757455044364929 : Rat) / 57414250243921717665572882771816844576224170408918008371472298610878942451511421862631753387451171875)
def q11EdgeS003G013082P01LogH2 : Rat := ((2340023484422300650494798451013069443700567862938762786122949225118713036576 : Rat) / 11699668917341746815903051270765369003631575011481880216740066351985107421875)
def q11EdgeS003G013082P01LogH3 : Rat := ((2384215869671802504632757947941076015817592207842383 : Rat) / 16688814455594628978105577203640875100910520645703125)
def q11EdgeS003G013082P01LogH4 : Rat := ((53983107398189532031742036 : Rat) / 485826634437763239440881875)
def q11EdgeS003G013082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082P01LogP1 : Rat := ((263359826451220306129 : Rat) / 4907339741795588277180625)
def q11EdgeS003G013082P01LogP2 : Rat := ((69358398188416878823200111771148474964641 : Rat) / 24081983341406391021797369702223484994098875390625)
def q11EdgeS003G013082P01LogP3 : Rat := ((18266215709836102085535609283705265887657841175922804470584689 : Rat) / 118178473912542897130333851219852212157894697085675557744849155070556640625)
def q11EdgeS003G013082P01LogP4 : Rat := ((4810587399262989778175490197212076423381329084864977193012354990593547146200258881 : Rat) / 579941921655774925914877603755725702790143135443616246176487864756352954055670927905371246337890625)
def q11EdgeS003G013082P01LogP5 : Rat := ((1266915462598328235175831892490620621831080865532646350021368655834586151680937998775589837423870981649 : Rat) / 2845972040074687810408348618068818065028505299586605694392552082307347136358685063021001852450162468446040768527984619140625)
def q11EdgeS003G013082P01LogP6 : Rat := ((333654636358263214779975482651243726269304511382427788733757716182586944265948644221824424372709223588470238145861521226721 : Rat) / 13966151696297582092452412137765712792632816355411643745568721894337137304880840452789306787942603271424715823743424030513539553318083286285400390625)
theorem q11EdgeS003G013082P01LogH6_exact : hsum (q11EdgeS003G013082P01LogY ^ 2) 6 0 = q11EdgeS003G013082P01LogH6 := by
  have hBridge1 : q11EdgeS003G013082P01LogY = N3.frac (16228364873) (2215251620425) := rfl
  have hInt2 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16228364873 : Int) * (16228364873 : Int) * (4907339741795588277180625 : Int) = (263359826451220306129 : Int) * 2215251620425 * 2215251620425 := rfl
  have hBridge6 : (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) = N3.frac (263359826451220306129) (4907339741795588277180625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P01LogY ^ 2) = (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) := pow_two q11EdgeS003G013082P01LogY
  have hBridge8 : (q11EdgeS003G013082P01LogY ^ 2) = N3.frac (263359826451220306129) (4907339741795588277180625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G013082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G013082P01LogH5_exact : hsum (q11EdgeS003G013082P01LogY ^ 2) 5 1 = q11EdgeS003G013082P01LogH5 := by
  have hBridge1 : q11EdgeS003G013082P01LogY = N3.frac (16228364873) (2215251620425) := rfl
  have hInt2 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16228364873 : Int) * (16228364873 : Int) * (4907339741795588277180625 : Int) = (263359826451220306129 : Int) * 2215251620425 * 2215251620425 := rfl
  have hBridge6 : (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) = N3.frac (263359826451220306129) (4907339741795588277180625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P01LogY ^ 2) = (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) := pow_two q11EdgeS003G013082P01LogY
  have hBridge8 : (q11EdgeS003G013082P01LogY ^ 2) = N3.frac (263359826451220306129) (4907339741795588277180625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (263359826451220306129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4907339741795588277180625 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G013082P01LogY ^ 2) * q11EdgeS003G013082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082P01LogY ^ 2) * q11EdgeS003G013082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082P01LogY ^ 2) * q11EdgeS003G013082P01LogH6)) = q11EdgeS003G013082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P01LogY ^ 2) 5 0 q11EdgeS003G013082P01LogH6 q11EdgeS003G013082P01LogH5 q11EdgeS003G013082P01LogH6_exact hBridge32
theorem q11EdgeS003G013082P01LogH4_exact : hsum (q11EdgeS003G013082P01LogY ^ 2) 4 2 = q11EdgeS003G013082P01LogH4 := by
  have hBridge1 : q11EdgeS003G013082P01LogY = N3.frac (16228364873) (2215251620425) := rfl
  have hInt2 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16228364873 : Int) * (16228364873 : Int) * (4907339741795588277180625 : Int) = (263359826451220306129 : Int) * 2215251620425 * 2215251620425 := rfl
  have hBridge6 : (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) = N3.frac (263359826451220306129) (4907339741795588277180625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P01LogY ^ 2) = (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) := pow_two q11EdgeS003G013082P01LogY
  have hBridge8 : (q11EdgeS003G013082P01LogY ^ 2) = N3.frac (263359826451220306129) (4907339741795588277180625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P01LogH4 = N3.frac (53983107398189532031742036) (485826634437763239440881875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53980737159751471048986875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (263359826451220306129 : Int) * (1 : Int) * (53980737159751471048986875 : Int) = (263359826451220306129 : Int) * 4907339741795588277180625 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G013082P01LogY ^ 2) * q11EdgeS003G013082P01LogH5) = N3.frac (263359826451220306129) (53980737159751471048986875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53980737159751471048986875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (485826634437763239440881875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53980737159751471048986875 + (263359826451220306129 : Int) * 9) * (485826634437763239440881875 : Int) = (53983107398189532031742036 : Int) * 9 * 53980737159751471048986875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082P01LogY ^ 2) * q11EdgeS003G013082P01LogH5)) = N3.frac (53983107398189532031742036) (485826634437763239440881875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (485826634437763239440881875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (485826634437763239440881875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53983107398189532031742036 : Int) * 485826634437763239440881875 = (53983107398189532031742036 : Int) * 485826634437763239440881875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082P01LogY ^ 2) * q11EdgeS003G013082P01LogH5)) = q11EdgeS003G013082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P01LogY ^ 2) 4 1 q11EdgeS003G013082P01LogH5 q11EdgeS003G013082P01LogH4 q11EdgeS003G013082P01LogH5_exact hBridge32
theorem q11EdgeS003G013082P01LogH3_exact : hsum (q11EdgeS003G013082P01LogY ^ 2) 3 3 = q11EdgeS003G013082P01LogH3 := by
  have hBridge1 : q11EdgeS003G013082P01LogY = N3.frac (16228364873) (2215251620425) := rfl
  have hInt2 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16228364873 : Int) * (16228364873 : Int) * (4907339741795588277180625 : Int) = (263359826451220306129 : Int) * 2215251620425 * 2215251620425 := rfl
  have hBridge6 : (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) = N3.frac (263359826451220306129) (4907339741795588277180625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P01LogY ^ 2) = (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) := pow_two q11EdgeS003G013082P01LogY
  have hBridge8 : (q11EdgeS003G013082P01LogY ^ 2) = N3.frac (263359826451220306129) (4907339741795588277180625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P01LogH3 = N3.frac (2384215869671802504632757947941076015817592207842383) (16688814455594628978105577203640875100910520645703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P01LogH4 = N3.frac (53983107398189532031742036) (485826634437763239440881875) := rfl
  have hInt19 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (485826634437763239440881875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2384116350799232711157939600520125014415788663671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (263359826451220306129 : Int) * (53983107398189532031742036 : Int) * (2384116350799232711157939600520125014415788663671875 : Int) = (14216981795684782116906774421571628829077738644 : Int) * 4907339741795588277180625 * 485826634437763239440881875 := rfl
  have hBridge23 : ((q11EdgeS003G013082P01LogY ^ 2) * q11EdgeS003G013082P01LogH4) = N3.frac (14216981795684782116906774421571628829077738644) (2384116350799232711157939600520125014415788663671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2384116350799232711157939600520125014415788663671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16688814455594628978105577203640875100910520645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2384116350799232711157939600520125014415788663671875 + (14216981795684782116906774421571628829077738644 : Int) * 7) * (16688814455594628978105577203640875100910520645703125 : Int) = (2384215869671802504632757947941076015817592207842383 : Int) * 7 * 2384116350799232711157939600520125014415788663671875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082P01LogY ^ 2) * q11EdgeS003G013082P01LogH4)) = N3.frac (2384215869671802504632757947941076015817592207842383) (16688814455594628978105577203640875100910520645703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16688814455594628978105577203640875100910520645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16688814455594628978105577203640875100910520645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2384215869671802504632757947941076015817592207842383 : Int) * 16688814455594628978105577203640875100910520645703125 = (2384215869671802504632757947941076015817592207842383 : Int) * 16688814455594628978105577203640875100910520645703125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082P01LogY ^ 2) * q11EdgeS003G013082P01LogH4)) = q11EdgeS003G013082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P01LogY ^ 2) 3 2 q11EdgeS003G013082P01LogH4 q11EdgeS003G013082P01LogH3 q11EdgeS003G013082P01LogH4_exact hBridge32
theorem q11EdgeS003G013082P01LogH2_exact : hsum (q11EdgeS003G013082P01LogY ^ 2) 2 4 = q11EdgeS003G013082P01LogH2 := by
  have hBridge1 : q11EdgeS003G013082P01LogY = N3.frac (16228364873) (2215251620425) := rfl
  have hInt2 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16228364873 : Int) * (16228364873 : Int) * (4907339741795588277180625 : Int) = (263359826451220306129 : Int) * 2215251620425 * 2215251620425 := rfl
  have hBridge6 : (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) = N3.frac (263359826451220306129) (4907339741795588277180625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P01LogY ^ 2) = (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) := pow_two q11EdgeS003G013082P01LogY
  have hBridge8 : (q11EdgeS003G013082P01LogY ^ 2) = N3.frac (263359826451220306129) (4907339741795588277180625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P01LogH2 = N3.frac (2340023484422300650494798451013069443700567862938762786122949225118713036576) (11699668917341746815903051270765369003631575011481880216740066351985107421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P01LogH3 = N3.frac (2384215869671802504632757947941076015817592207842383) (16688814455594628978105577203640875100910520645703125) := rfl
  have hInt19 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16688814455594628978105577203640875100910520645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11699668917341746815903051270765369003631575011481880216740066351985107421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (263359826451220306129 : Int) * (2384215869671802504632757947941076015817592207842383 : Int) * (11699668917341746815903051270765369003631575011481880216740066351985107421875 : Int) = (89700953951287314188196859995642974252860642386742774935954721691552201 : Int) * 4907339741795588277180625 * 16688814455594628978105577203640875100910520645703125 := rfl
  have hBridge23 : ((q11EdgeS003G013082P01LogY ^ 2) * q11EdgeS003G013082P01LogH3) = N3.frac (89700953951287314188196859995642974252860642386742774935954721691552201) (11699668917341746815903051270765369003631575011481880216740066351985107421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11699668917341746815903051270765369003631575011481880216740066351985107421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11699668917341746815903051270765369003631575011481880216740066351985107421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11699668917341746815903051270765369003631575011481880216740066351985107421875 + (89700953951287314188196859995642974252860642386742774935954721691552201 : Int) * 5) * (11699668917341746815903051270765369003631575011481880216740066351985107421875 : Int) = (2340023484422300650494798451013069443700567862938762786122949225118713036576 : Int) * 5 * 11699668917341746815903051270765369003631575011481880216740066351985107421875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082P01LogY ^ 2) * q11EdgeS003G013082P01LogH3)) = N3.frac (2340023484422300650494798451013069443700567862938762786122949225118713036576) (11699668917341746815903051270765369003631575011481880216740066351985107421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11699668917341746815903051270765369003631575011481880216740066351985107421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11699668917341746815903051270765369003631575011481880216740066351985107421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2340023484422300650494798451013069443700567862938762786122949225118713036576 : Int) * 11699668917341746815903051270765369003631575011481880216740066351985107421875 = (2340023484422300650494798451013069443700567862938762786122949225118713036576 : Int) * 11699668917341746815903051270765369003631575011481880216740066351985107421875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082P01LogY ^ 2) * q11EdgeS003G013082P01LogH3)) = q11EdgeS003G013082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P01LogY ^ 2) 2 3 q11EdgeS003G013082P01LogH3 q11EdgeS003G013082P01LogH2 q11EdgeS003G013082P01LogH3_exact hBridge32
theorem q11EdgeS003G013082P01LogH1_exact : hsum (q11EdgeS003G013082P01LogY ^ 2) 1 5 = q11EdgeS003G013082P01LogH1 := by
  have hBridge1 : q11EdgeS003G013082P01LogY = N3.frac (16228364873) (2215251620425) := rfl
  have hInt2 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16228364873 : Int) * (16228364873 : Int) * (4907339741795588277180625 : Int) = (263359826451220306129 : Int) * 2215251620425 * 2215251620425 := rfl
  have hBridge6 : (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) = N3.frac (263359826451220306129) (4907339741795588277180625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P01LogY ^ 2) = (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) := pow_two q11EdgeS003G013082P01LogY
  have hBridge8 : (q11EdgeS003G013082P01LogY ^ 2) = N3.frac (263359826451220306129) (4907339741795588277180625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P01LogH1 = N3.frac (19138699682819321792113785000635142802359530640192387374201834519940116493034187596905757455044364929) (57414250243921717665572882771816844576224170408918008371472298610878942451511421862631753387451171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P01LogH2 = N3.frac (2340023484422300650494798451013069443700567862938762786122949225118713036576) (11699668917341746815903051270765369003631575011481880216740066351985107421875) := rfl
  have hInt19 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11699668917341746815903051270765369003631575011481880216740066351985107421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57414250243921717665572882771816844576224170408918008371472298610878942451511421862631753387451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (263359826451220306129 : Int) * (2340023484422300650494798451013069443700567862938762786122949225118713036576 : Int) * (57414250243921717665572882771816844576224170408918008371472298610878942451511421862631753387451171875 : Int) = (616268178749236922824076696194610284807170553051250377734982980469009197046976028506325893974304 : Int) * 4907339741795588277180625 * 11699668917341746815903051270765369003631575011481880216740066351985107421875 := rfl
  have hBridge23 : ((q11EdgeS003G013082P01LogY ^ 2) * q11EdgeS003G013082P01LogH2) = N3.frac (616268178749236922824076696194610284807170553051250377734982980469009197046976028506325893974304) (57414250243921717665572882771816844576224170408918008371472298610878942451511421862631753387451171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57414250243921717665572882771816844576224170408918008371472298610878942451511421862631753387451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57414250243921717665572882771816844576224170408918008371472298610878942451511421862631753387451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57414250243921717665572882771816844576224170408918008371472298610878942451511421862631753387451171875 + (616268178749236922824076696194610284807170553051250377734982980469009197046976028506325893974304 : Int) * 3) * (57414250243921717665572882771816844576224170408918008371472298610878942451511421862631753387451171875 : Int) = (19138699682819321792113785000635142802359530640192387374201834519940116493034187596905757455044364929 : Int) * 3 * 57414250243921717665572882771816844576224170408918008371472298610878942451511421862631753387451171875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082P01LogY ^ 2) * q11EdgeS003G013082P01LogH2)) = N3.frac (19138699682819321792113785000635142802359530640192387374201834519940116493034187596905757455044364929) (57414250243921717665572882771816844576224170408918008371472298610878942451511421862631753387451171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57414250243921717665572882771816844576224170408918008371472298610878942451511421862631753387451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57414250243921717665572882771816844576224170408918008371472298610878942451511421862631753387451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19138699682819321792113785000635142802359530640192387374201834519940116493034187596905757455044364929 : Int) * 57414250243921717665572882771816844576224170408918008371472298610878942451511421862631753387451171875 = (19138699682819321792113785000635142802359530640192387374201834519940116493034187596905757455044364929 : Int) * 57414250243921717665572882771816844576224170408918008371472298610878942451511421862631753387451171875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082P01LogY ^ 2) * q11EdgeS003G013082P01LogH2)) = q11EdgeS003G013082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P01LogY ^ 2) 1 4 q11EdgeS003G013082P01LogH2 q11EdgeS003G013082P01LogH1 q11EdgeS003G013082P01LogH2_exact hBridge32
theorem q11EdgeS003G013082P01LogH0_exact : hsum (q11EdgeS003G013082P01LogY ^ 2) 0 6 = q11EdgeS003G013082P01LogH0 := by
  have hBridge1 : q11EdgeS003G013082P01LogY = N3.frac (16228364873) (2215251620425) := rfl
  have hInt2 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16228364873 : Int) * (16228364873 : Int) * (4907339741795588277180625 : Int) = (263359826451220306129 : Int) * 2215251620425 * 2215251620425 := rfl
  have hBridge6 : (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) = N3.frac (263359826451220306129) (4907339741795588277180625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P01LogY ^ 2) = (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) := pow_two q11EdgeS003G013082P01LogY
  have hBridge8 : (q11EdgeS003G013082P01LogY ^ 2) = N3.frac (263359826451220306129) (4907339741795588277180625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P01LogH0 = N3.frac (281756272332021062552132915012983790861885926695047522778967038904837861428368967232055490659011381693660045768923017066271716) (281751231967394093230426513188812988437822024659073963744862656148427366499509821239079183392566084376158036084270477294921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P01LogH1 = N3.frac (19138699682819321792113785000635142802359530640192387374201834519940116493034187596905757455044364929) (57414250243921717665572882771816844576224170408918008371472298610878942451511421862631753387451171875) := rfl
  have hInt19 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57414250243921717665572882771816844576224170408918008371472298610878942451511421862631753387451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (281751231967394093230426513188812988437822024659073963744862656148427366499509821239079183392566084376158036084270477294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (263359826451220306129 : Int) * (19138699682819321792113785000635142802359530640192387374201834519940116493034187596905757455044364929 : Int) * (281751231967394093230426513188812988437822024659073963744862656148427366499509821239079183392566084376158036084270477294921875 : Int) = (5040364626969321706401824170802424063902035973559034104382756410494928859145992976307266445297317502009684652539771349841 : Int) * 4907339741795588277180625 * 57414250243921717665572882771816844576224170408918008371472298610878942451511421862631753387451171875 := rfl
  have hBridge23 : ((q11EdgeS003G013082P01LogY ^ 2) * q11EdgeS003G013082P01LogH1) = N3.frac (5040364626969321706401824170802424063902035973559034104382756410494928859145992976307266445297317502009684652539771349841) (281751231967394093230426513188812988437822024659073963744862656148427366499509821239079183392566084376158036084270477294921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (281751231967394093230426513188812988437822024659073963744862656148427366499509821239079183392566084376158036084270477294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (281751231967394093230426513188812988437822024659073963744862656148427366499509821239079183392566084376158036084270477294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 281751231967394093230426513188812988437822024659073963744862656148427366499509821239079183392566084376158036084270477294921875 + (5040364626969321706401824170802424063902035973559034104382756410494928859145992976307266445297317502009684652539771349841 : Int) * 1) * (281751231967394093230426513188812988437822024659073963744862656148427366499509821239079183392566084376158036084270477294921875 : Int) = (281756272332021062552132915012983790861885926695047522778967038904837861428368967232055490659011381693660045768923017066271716 : Int) * 1 * 281751231967394093230426513188812988437822024659073963744862656148427366499509821239079183392566084376158036084270477294921875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082P01LogY ^ 2) * q11EdgeS003G013082P01LogH1)) = N3.frac (281756272332021062552132915012983790861885926695047522778967038904837861428368967232055490659011381693660045768923017066271716) (281751231967394093230426513188812988437822024659073963744862656148427366499509821239079183392566084376158036084270477294921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (281751231967394093230426513188812988437822024659073963744862656148427366499509821239079183392566084376158036084270477294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (281751231967394093230426513188812988437822024659073963744862656148427366499509821239079183392566084376158036084270477294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (281756272332021062552132915012983790861885926695047522778967038904837861428368967232055490659011381693660045768923017066271716 : Int) * 281751231967394093230426513188812988437822024659073963744862656148427366499509821239079183392566084376158036084270477294921875 = (281756272332021062552132915012983790861885926695047522778967038904837861428368967232055490659011381693660045768923017066271716 : Int) * 281751231967394093230426513188812988437822024659073963744862656148427366499509821239079183392566084376158036084270477294921875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082P01LogY ^ 2) * q11EdgeS003G013082P01LogH1)) = q11EdgeS003G013082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P01LogY ^ 2) 0 5 q11EdgeS003G013082P01LogH1 q11EdgeS003G013082P01LogH0 q11EdgeS003G013082P01LogH1_exact hBridge32
theorem q11EdgeS003G013082P01LogP0_exact : (q11EdgeS003G013082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G013082P01LogP0 := by
  have hBridge1 : q11EdgeS003G013082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G013082P01LogP1_exact : (q11EdgeS003G013082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G013082P01LogP1 := by
  have hBridge1 : q11EdgeS003G013082P01LogP1 = N3.frac (263359826451220306129) (4907339741795588277180625) := rfl
  have hBridge2 : q11EdgeS003G013082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082P01LogY = N3.frac (16228364873) (2215251620425) := rfl
  have hInt4 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16228364873 : Int) * (16228364873 : Int) * (4907339741795588277180625 : Int) = (263359826451220306129 : Int) * 2215251620425 * 2215251620425 := rfl
  have hBridge8 : (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) = N3.frac (263359826451220306129) (4907339741795588277180625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P01LogY ^ 2) = (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) := pow_two q11EdgeS003G013082P01LogY
  have hBridge10 : (q11EdgeS003G013082P01LogY ^ 2) = N3.frac (263359826451220306129) (4907339741795588277180625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (263359826451220306129 : Int) * (4907339741795588277180625 : Int) = (263359826451220306129 : Int) * 1 * 4907339741795588277180625 := rfl
  have hBridge15 : (q11EdgeS003G013082P01LogP0 * (q11EdgeS003G013082P01LogY ^ 2)) = N3.frac (263359826451220306129) (4907339741795588277180625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (263359826451220306129 : Int) * 4907339741795588277180625 = (263359826451220306129 : Int) * 4907339741795588277180625 := rfl
  have hBridge19 : (q11EdgeS003G013082P01LogP0 * (q11EdgeS003G013082P01LogY ^ 2)) = q11EdgeS003G013082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P01LogY ^ 2) 0 q11EdgeS003G013082P01LogP0 q11EdgeS003G013082P01LogP1 q11EdgeS003G013082P01LogP0_exact hBridge19
theorem q11EdgeS003G013082P01LogP2_exact : (q11EdgeS003G013082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G013082P01LogP2 := by
  have hBridge1 : q11EdgeS003G013082P01LogP2 = N3.frac (69358398188416878823200111771148474964641) (24081983341406391021797369702223484994098875390625) := rfl
  have hBridge2 : q11EdgeS003G013082P01LogP1 = N3.frac (263359826451220306129) (4907339741795588277180625) := rfl
  have hBridge3 : q11EdgeS003G013082P01LogY = N3.frac (16228364873) (2215251620425) := rfl
  have hInt4 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16228364873 : Int) * (16228364873 : Int) * (4907339741795588277180625 : Int) = (263359826451220306129 : Int) * 2215251620425 * 2215251620425 := rfl
  have hBridge8 : (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) = N3.frac (263359826451220306129) (4907339741795588277180625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P01LogY ^ 2) = (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) := pow_two q11EdgeS003G013082P01LogY
  have hBridge10 : (q11EdgeS003G013082P01LogY ^ 2) = N3.frac (263359826451220306129) (4907339741795588277180625) := hBridge9.trans hBridge8
  have hInt11 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24081983341406391021797369702223484994098875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (263359826451220306129 : Int) * (263359826451220306129 : Int) * (24081983341406391021797369702223484994098875390625 : Int) = (69358398188416878823200111771148474964641 : Int) * 4907339741795588277180625 * 4907339741795588277180625 := rfl
  have hBridge15 : (q11EdgeS003G013082P01LogP1 * (q11EdgeS003G013082P01LogY ^ 2)) = N3.frac (69358398188416878823200111771148474964641) (24081983341406391021797369702223484994098875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24081983341406391021797369702223484994098875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24081983341406391021797369702223484994098875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69358398188416878823200111771148474964641 : Int) * 24081983341406391021797369702223484994098875390625 = (69358398188416878823200111771148474964641 : Int) * 24081983341406391021797369702223484994098875390625 := rfl
  have hBridge19 : (q11EdgeS003G013082P01LogP1 * (q11EdgeS003G013082P01LogY ^ 2)) = q11EdgeS003G013082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P01LogY ^ 2) 1 q11EdgeS003G013082P01LogP1 q11EdgeS003G013082P01LogP2 q11EdgeS003G013082P01LogP1_exact hBridge19
theorem q11EdgeS003G013082P01LogP3_exact : (q11EdgeS003G013082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G013082P01LogP3 := by
  have hBridge1 : q11EdgeS003G013082P01LogP3 = N3.frac (18266215709836102085535609283705265887657841175922804470584689) (118178473912542897130333851219852212157894697085675557744849155070556640625) := rfl
  have hBridge2 : q11EdgeS003G013082P01LogP2 = N3.frac (69358398188416878823200111771148474964641) (24081983341406391021797369702223484994098875390625) := rfl
  have hBridge3 : q11EdgeS003G013082P01LogY = N3.frac (16228364873) (2215251620425) := rfl
  have hInt4 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16228364873 : Int) * (16228364873 : Int) * (4907339741795588277180625 : Int) = (263359826451220306129 : Int) * 2215251620425 * 2215251620425 := rfl
  have hBridge8 : (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) = N3.frac (263359826451220306129) (4907339741795588277180625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P01LogY ^ 2) = (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) := pow_two q11EdgeS003G013082P01LogY
  have hBridge10 : (q11EdgeS003G013082P01LogY ^ 2) = N3.frac (263359826451220306129) (4907339741795588277180625) := hBridge9.trans hBridge8
  have hInt11 : (24081983341406391021797369702223484994098875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (118178473912542897130333851219852212157894697085675557744849155070556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69358398188416878823200111771148474964641 : Int) * (263359826451220306129 : Int) * (118178473912542897130333851219852212157894697085675557744849155070556640625 : Int) = (18266215709836102085535609283705265887657841175922804470584689 : Int) * 24081983341406391021797369702223484994098875390625 * 4907339741795588277180625 := rfl
  have hBridge15 : (q11EdgeS003G013082P01LogP2 * (q11EdgeS003G013082P01LogY ^ 2)) = N3.frac (18266215709836102085535609283705265887657841175922804470584689) (118178473912542897130333851219852212157894697085675557744849155070556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (118178473912542897130333851219852212157894697085675557744849155070556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (118178473912542897130333851219852212157894697085675557744849155070556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18266215709836102085535609283705265887657841175922804470584689 : Int) * 118178473912542897130333851219852212157894697085675557744849155070556640625 = (18266215709836102085535609283705265887657841175922804470584689 : Int) * 118178473912542897130333851219852212157894697085675557744849155070556640625 := rfl
  have hBridge19 : (q11EdgeS003G013082P01LogP2 * (q11EdgeS003G013082P01LogY ^ 2)) = q11EdgeS003G013082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P01LogY ^ 2) 2 q11EdgeS003G013082P01LogP2 q11EdgeS003G013082P01LogP3 q11EdgeS003G013082P01LogP2_exact hBridge19
theorem q11EdgeS003G013082P01LogP4_exact : (q11EdgeS003G013082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G013082P01LogP4 := by
  have hBridge1 : q11EdgeS003G013082P01LogP4 = N3.frac (4810587399262989778175490197212076423381329084864977193012354990593547146200258881) (579941921655774925914877603755725702790143135443616246176487864756352954055670927905371246337890625) := rfl
  have hBridge2 : q11EdgeS003G013082P01LogP3 = N3.frac (18266215709836102085535609283705265887657841175922804470584689) (118178473912542897130333851219852212157894697085675557744849155070556640625) := rfl
  have hBridge3 : q11EdgeS003G013082P01LogY = N3.frac (16228364873) (2215251620425) := rfl
  have hInt4 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16228364873 : Int) * (16228364873 : Int) * (4907339741795588277180625 : Int) = (263359826451220306129 : Int) * 2215251620425 * 2215251620425 := rfl
  have hBridge8 : (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) = N3.frac (263359826451220306129) (4907339741795588277180625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P01LogY ^ 2) = (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) := pow_two q11EdgeS003G013082P01LogY
  have hBridge10 : (q11EdgeS003G013082P01LogY ^ 2) = N3.frac (263359826451220306129) (4907339741795588277180625) := hBridge9.trans hBridge8
  have hInt11 : (118178473912542897130333851219852212157894697085675557744849155070556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (579941921655774925914877603755725702790143135443616246176487864756352954055670927905371246337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18266215709836102085535609283705265887657841175922804470584689 : Int) * (263359826451220306129 : Int) * (579941921655774925914877603755725702790143135443616246176487864756352954055670927905371246337890625 : Int) = (4810587399262989778175490197212076423381329084864977193012354990593547146200258881 : Int) * 118178473912542897130333851219852212157894697085675557744849155070556640625 * 4907339741795588277180625 := rfl
  have hBridge15 : (q11EdgeS003G013082P01LogP3 * (q11EdgeS003G013082P01LogY ^ 2)) = N3.frac (4810587399262989778175490197212076423381329084864977193012354990593547146200258881) (579941921655774925914877603755725702790143135443616246176487864756352954055670927905371246337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (579941921655774925914877603755725702790143135443616246176487864756352954055670927905371246337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (579941921655774925914877603755725702790143135443616246176487864756352954055670927905371246337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4810587399262989778175490197212076423381329084864977193012354990593547146200258881 : Int) * 579941921655774925914877603755725702790143135443616246176487864756352954055670927905371246337890625 = (4810587399262989778175490197212076423381329084864977193012354990593547146200258881 : Int) * 579941921655774925914877603755725702790143135443616246176487864756352954055670927905371246337890625 := rfl
  have hBridge19 : (q11EdgeS003G013082P01LogP3 * (q11EdgeS003G013082P01LogY ^ 2)) = q11EdgeS003G013082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P01LogY ^ 2) 3 q11EdgeS003G013082P01LogP3 q11EdgeS003G013082P01LogP4 q11EdgeS003G013082P01LogP3_exact hBridge19
theorem q11EdgeS003G013082P01LogP5_exact : (q11EdgeS003G013082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G013082P01LogP5 := by
  have hBridge1 : q11EdgeS003G013082P01LogP5 = N3.frac (1266915462598328235175831892490620621831080865532646350021368655834586151680937998775589837423870981649) (2845972040074687810408348618068818065028505299586605694392552082307347136358685063021001852450162468446040768527984619140625) := rfl
  have hBridge2 : q11EdgeS003G013082P01LogP4 = N3.frac (4810587399262989778175490197212076423381329084864977193012354990593547146200258881) (579941921655774925914877603755725702790143135443616246176487864756352954055670927905371246337890625) := rfl
  have hBridge3 : q11EdgeS003G013082P01LogY = N3.frac (16228364873) (2215251620425) := rfl
  have hInt4 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16228364873 : Int) * (16228364873 : Int) * (4907339741795588277180625 : Int) = (263359826451220306129 : Int) * 2215251620425 * 2215251620425 := rfl
  have hBridge8 : (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) = N3.frac (263359826451220306129) (4907339741795588277180625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P01LogY ^ 2) = (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) := pow_two q11EdgeS003G013082P01LogY
  have hBridge10 : (q11EdgeS003G013082P01LogY ^ 2) = N3.frac (263359826451220306129) (4907339741795588277180625) := hBridge9.trans hBridge8
  have hInt11 : (579941921655774925914877603755725702790143135443616246176487864756352954055670927905371246337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2845972040074687810408348618068818065028505299586605694392552082307347136358685063021001852450162468446040768527984619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4810587399262989778175490197212076423381329084864977193012354990593547146200258881 : Int) * (263359826451220306129 : Int) * (2845972040074687810408348618068818065028505299586605694392552082307347136358685063021001852450162468446040768527984619140625 : Int) = (1266915462598328235175831892490620621831080865532646350021368655834586151680937998775589837423870981649 : Int) * 579941921655774925914877603755725702790143135443616246176487864756352954055670927905371246337890625 * 4907339741795588277180625 := rfl
  have hBridge15 : (q11EdgeS003G013082P01LogP4 * (q11EdgeS003G013082P01LogY ^ 2)) = N3.frac (1266915462598328235175831892490620621831080865532646350021368655834586151680937998775589837423870981649) (2845972040074687810408348618068818065028505299586605694392552082307347136358685063021001852450162468446040768527984619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2845972040074687810408348618068818065028505299586605694392552082307347136358685063021001852450162468446040768527984619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2845972040074687810408348618068818065028505299586605694392552082307347136358685063021001852450162468446040768527984619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1266915462598328235175831892490620621831080865532646350021368655834586151680937998775589837423870981649 : Int) * 2845972040074687810408348618068818065028505299586605694392552082307347136358685063021001852450162468446040768527984619140625 = (1266915462598328235175831892490620621831080865532646350021368655834586151680937998775589837423870981649 : Int) * 2845972040074687810408348618068818065028505299586605694392552082307347136358685063021001852450162468446040768527984619140625 := rfl
  have hBridge19 : (q11EdgeS003G013082P01LogP4 * (q11EdgeS003G013082P01LogY ^ 2)) = q11EdgeS003G013082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P01LogY ^ 2) 4 q11EdgeS003G013082P01LogP4 q11EdgeS003G013082P01LogP5 q11EdgeS003G013082P01LogP4_exact hBridge19
theorem q11EdgeS003G013082P01LogP6_exact : (q11EdgeS003G013082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G013082P01LogP6 := by
  have hBridge1 : q11EdgeS003G013082P01LogP6 = N3.frac (333654636358263214779975482651243726269304511382427788733757716182586944265948644221824424372709223588470238145861521226721) (13966151696297582092452412137765712792632816355411643745568721894337137304880840452789306787942603271424715823743424030513539553318083286285400390625) := rfl
  have hBridge2 : q11EdgeS003G013082P01LogP5 = N3.frac (1266915462598328235175831892490620621831080865532646350021368655834586151680937998775589837423870981649) (2845972040074687810408348618068818065028505299586605694392552082307347136358685063021001852450162468446040768527984619140625) := rfl
  have hBridge3 : q11EdgeS003G013082P01LogY = N3.frac (16228364873) (2215251620425) := rfl
  have hInt4 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16228364873 : Int) * (16228364873 : Int) * (4907339741795588277180625 : Int) = (263359826451220306129 : Int) * 2215251620425 * 2215251620425 := rfl
  have hBridge8 : (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) = N3.frac (263359826451220306129) (4907339741795588277180625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P01LogY ^ 2) = (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) := pow_two q11EdgeS003G013082P01LogY
  have hBridge10 : (q11EdgeS003G013082P01LogY ^ 2) = N3.frac (263359826451220306129) (4907339741795588277180625) := hBridge9.trans hBridge8
  have hInt11 : (2845972040074687810408348618068818065028505299586605694392552082307347136358685063021001852450162468446040768527984619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13966151696297582092452412137765712792632816355411643745568721894337137304880840452789306787942603271424715823743424030513539553318083286285400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1266915462598328235175831892490620621831080865532646350021368655834586151680937998775589837423870981649 : Int) * (263359826451220306129 : Int) * (13966151696297582092452412137765712792632816355411643745568721894337137304880840452789306787942603271424715823743424030513539553318083286285400390625 : Int) = (333654636358263214779975482651243726269304511382427788733757716182586944265948644221824424372709223588470238145861521226721 : Int) * 2845972040074687810408348618068818065028505299586605694392552082307347136358685063021001852450162468446040768527984619140625 * 4907339741795588277180625 := rfl
  have hBridge15 : (q11EdgeS003G013082P01LogP5 * (q11EdgeS003G013082P01LogY ^ 2)) = N3.frac (333654636358263214779975482651243726269304511382427788733757716182586944265948644221824424372709223588470238145861521226721) (13966151696297582092452412137765712792632816355411643745568721894337137304880840452789306787942603271424715823743424030513539553318083286285400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13966151696297582092452412137765712792632816355411643745568721894337137304880840452789306787942603271424715823743424030513539553318083286285400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13966151696297582092452412137765712792632816355411643745568721894337137304880840452789306787942603271424715823743424030513539553318083286285400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (333654636358263214779975482651243726269304511382427788733757716182586944265948644221824424372709223588470238145861521226721 : Int) * 13966151696297582092452412137765712792632816355411643745568721894337137304880840452789306787942603271424715823743424030513539553318083286285400390625 = (333654636358263214779975482651243726269304511382427788733757716182586944265948644221824424372709223588470238145861521226721 : Int) * 13966151696297582092452412137765712792632816355411643745568721894337137304880840452789306787942603271424715823743424030513539553318083286285400390625 := rfl
  have hBridge19 : (q11EdgeS003G013082P01LogP5 * (q11EdgeS003G013082P01LogY ^ 2)) = q11EdgeS003G013082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P01LogY ^ 2) 5 q11EdgeS003G013082P01LogP5 q11EdgeS003G013082P01LogP6 q11EdgeS003G013082P01LogP5_exact hBridge19
def q11EdgeS003G013082P01LogPositive : QI := ⟨((1540356537797 : Rat) / 1099511627776), ((1540356537799 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G013082P01LogPositive_exact : logPos q11EdgeS003G013082P01LogArgument q11EdgeS003G013082P01LogK = q11EdgeS003G013082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G013082P01LogArgument q11EdgeS003G013082P01LogK q11EdgeS003G013082P01LogDown q11EdgeS003G013082P01LogUp q11EdgeS003G013082P01LogY q11EdgeS003G013082P01LogH0 q11EdgeS003G013082P01LogP6 q11EdgeS003G013082P01LogPositive
    q11EdgeS003G013082P01LogDown_exact q11EdgeS003G013082P01LogUp_exact q11EdgeS003G013082P01LogY_exact q11EdgeS003G013082P01LogH0_exact q11EdgeS003G013082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P01LogDown = N3.frac (1115739992649) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G013082P01LogUp = N3.frac (557869996325) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G013082P01LogY = N3.frac (16228364873) (2215251620425) := rfl
  have hBridge7 : q11EdgeS003G013082P01LogH0 = N3.frac (281756272332021062552132915012983790861885926695047522778967038904837861428368967232055490659011381693660045768923017066271716) (281751231967394093230426513188812988437822024659073963744862656148427366499509821239079183392566084376158036084270477294921875) := rfl
  have hBridge8 : q11EdgeS003G013082P01LogP6 = N3.frac (333654636358263214779975482651243726269304511382427788733757716182586944265948644221824424372709223588470238145861521226721) (13966151696297582092452412137765712792632816355411643745568721894337137304880840452789306787942603271424715823743424030513539553318083286285400390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1115739992649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1115739992648 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G013082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2215251620425 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2215251620424 rfl
  have hInt15 : (0 : Int) * 2215251620425 ≤ (16228364873 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16228364873 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G013082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (281751231967394093230426513188812988437822024659073963744862656148427366499509821239079183392566084376158036084270477294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (624149873172509825793275856255400606619172029483767906365734700301873312953454491468072242345267767313181364671565796681563854217529296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16228364873 : Int) * (281756272332021062552132915012983790861885926695047522778967038904837861428368967232055490659011381693660045768923017066271716 : Int) * (624149873172509825793275856255400606619172029483767906365734700301873312953454491468072242345267767313181364671565796681563854217529296875 : Int) = (4572443592660392404617169529223800490541407967310962201731856037388095140164584553511977364197479927584587933559962565199463429007832068 : Int) * 2215251620425 * 281751231967394093230426513188812988437822024659073963744862656148427366499509821239079183392566084376158036084270477294921875 := rfl
  have hBridge21 : (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogH0) = N3.frac (4572443592660392404617169529223800490541407967310962201731856037388095140164584553511977364197479927584587933559962565199463429007832068) (624149873172509825793275856255400606619172029483767906365734700301873312953454491468072242345267767313181364671565796681563854217529296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (624149873172509825793275856255400606619172029483767906365734700301873312953454491468072242345267767313181364671565796681563854217529296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (624149873172509825793275856255400606619172029483767906365734700301873312953454491468072242345267767313181364671565796681563854217529296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4572443592660392404617169529223800490541407967310962201731856037388095140164584553511977364197479927584587933559962565199463429007832068 : Int) * (624149873172509825793275856255400606619172029483767906365734700301873312953454491468072242345267767313181364671565796681563854217529296875 : Int) = (9144887185320784809234339058447600981082815934621924403463712074776190280329169107023954728394959855169175867119925130398926858015664136 : Int) * 1 * 624149873172509825793275856255400606619172029483767906365734700301873312953454491468072242345267767313181364671565796681563854217529296875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogH0)) = N3.frac (9144887185320784809234339058447600981082815934621924403463712074776190280329169107023954728394959855169175867119925130398926858015664136) (624149873172509825793275856255400606619172029483767906365734700301873312953454491468072242345267767313181364671565796681563854217529296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13966151696297582092452412137765712792632816355411643745568721894337137304880840452789306787942603271424715823743424030513539553318083286285400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (30938540176324581203314668150385433602884998433357086525283927589626519045892999074577402573102303748916507826942758773033003140390214685398842394351959228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16228364873 : Int) * (333654636358263214779975482651243726269304511382427788733757716182586944265948644221824424372709223588470238145861521226721 : Int) * (30938540176324581203314668150385433602884998433357086525283927589626519045892999074577402573102303748916507826942758773033003140390214685398842394351959228515625 : Int) = (5414669180390027398023408546458664597150408670659019796145978870590197620593929747911429908463519423926233420532243761398062945371433 : Int) * 2215251620425 * 13966151696297582092452412137765712792632816355411643745568721894337137304880840452789306787942603271424715823743424030513539553318083286285400390625 := rfl
  have hBridge31 : (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogP6) = N3.frac (5414669180390027398023408546458664597150408670659019796145978870590197620593929747911429908463519423926233420532243761398062945371433) (30938540176324581203314668150385433602884998433357086525283927589626519045892999074577402573102303748916507826942758773033003140390214685398842394351959228515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2215251620425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (16228364873 : Int) * (16228364873 : Int) * (4907339741795588277180625 : Int) = (263359826451220306129 : Int) * 2215251620425 * 2215251620425 := rfl
  have hBridge36 : (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) = N3.frac (263359826451220306129) (4907339741795588277180625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G013082P01LogY ^ 2) = (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogY) := pow_two q11EdgeS003G013082P01LogY
  have hBridge38 : (q11EdgeS003G013082P01LogY ^ 2) = N3.frac (263359826451220306129) (4907339741795588277180625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4907339741795588277180625 - (263359826451220306129 : Int) * 1) * (4907339741795588277180625 : Int) = (4907076381969137056874496 : Int) * 1 * 4907339741795588277180625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G013082P01LogY ^ 2)) = N3.frac (4907076381969137056874496) (4907339741795588277180625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (30938540176324581203314668150385433602884998433357086525283927589626519045892999074577402573102303748916507826942758773033003140390214685398842394351959228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4907339741795588277180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (30936879812665204805814188515542048494728949685323984029399997850721666563847749835527352238283437353694856037744901438179007080406628433920000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4907076381969137056874496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5414669180390027398023408546458664597150408670659019796145978870590197620593929747911429908463519423926233420532243761398062945371433 : Int) * 4907339741795588277180625 * (30936879812665204805814188515542048494728949685323984029399997850721666563847749835527352238283437353694856037744901438179007080406628433920000000000000000000000 : Int) = (5414669180390027398023408546458664597150408670659019796145978870590197620593929747911429908463519423926233420532243761398062945371433 : Int) * 30938540176324581203314668150385433602884998433357086525283927589626519045892999074577402573102303748916507826942758773033003140390214685398842394351959228515625 * (4907076381969137056874496 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogP6) / ((1 : Rat) - (q11EdgeS003G013082P01LogY ^ 2))) = N3.frac (5414669180390027398023408546458664597150408670659019796145978870590197620593929747911429908463519423926233420532243761398062945371433) (30936879812665204805814188515542048494728949685323984029399997850721666563847749835527352238283437353694856037744901438179007080406628433920000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (30936879812665204805814188515542048494728949685323984029399997850721666563847749835527352238283437353694856037744901438179007080406628433920000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15468439906332602402907094257771024247364474842661992014699998925360833281923874917763676119141718676847428018872450719089503540203314216960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5414669180390027398023408546458664597150408670659019796145978870590197620593929747911429908463519423926233420532243761398062945371433 : Int) * (15468439906332602402907094257771024247364474842661992014699998925360833281923874917763676119141718676847428018872450719089503540203314216960000000000000000000000 : Int) = (5414669180390027398023408546458664597150408670659019796145978870590197620593929747911429908463519423926233420532243761398062945371433 : Int) * 1 * 30936879812665204805814188515542048494728949685323984029399997850721666563847749835527352238283437353694856037744901438179007080406628433920000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogP6) / ((1 : Rat) - (q11EdgeS003G013082P01LogY ^ 2)))) = N3.frac (5414669180390027398023408546458664597150408670659019796145978870590197620593929747911429908463519423926233420532243761398062945371433) (15468439906332602402907094257771024247364474842661992014699998925360833281923874917763676119141718676847428018872450719089503540203314216960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G013082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G013082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G013082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G013082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((557869996325 : Int) * 1099511627776 - (1115739992649 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G013082P01LogUp - q11EdgeS003G013082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1115739992649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1115739992649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1115739992649 : Int) = (1 : Int) * 1099511627776 * (1115739992649 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G013082P01LogUp - q11EdgeS003G013082P01LogDown) / q11EdgeS003G013082P01LogDown) = N3.frac (1) (1115739992649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (624149873172509825793275856255400606619172029483767906365734700301873312953454491468072242345267767313181364671565796681563854217529296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (15468439906332602402907094257771024247364474842661992014699998925360833281923874917763676119141718676847428018872450719089503540203314216960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (510458516908975879295934110506443800163027669807845736485099964536907498303487872286201311931676716335965124622790873729953616826709369159680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((9144887185320784809234339058447600981082815934621924403463712074776190280329169107023954728394959855169175867119925130398926858015664136 : Int) * 15468439906332602402907094257771024247364474842661992014699998925360833281923874917763676119141718676847428018872450719089503540203314216960000000000000000000000 - (5414669180390027398023408546458664597150408670659019796145978870590197620593929747911429908463519423926233420532243761398062945371433 : Int) * 624149873172509825793275856255400606619172029483767906365734700301873312953454491468072242345267767313181364671565796681563854217529296875) * (510458516908975879295934110506443800163027669807845736485099964536907498303487872286201311931676716335965124622790873729953616826709369159680000000000000000000000 : Int) = (7479109987143307016334748980899112930817400263907383066801847394988057486898461042540966337792521690252624147292596253567491369038187811996679623909771109455287 : Int) * 624149873172509825793275856255400606619172029483767906365734700301873312953454491468072242345267767313181364671565796681563854217529296875 * 15468439906332602402907094257771024247364474842661992014699998925360833281923874917763676119141718676847428018872450719089503540203314216960000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogP6) / ((1 : Rat) - (q11EdgeS003G013082P01LogY ^ 2))))) = N3.frac (7479109987143307016334748980899112930817400263907383066801847394988057486898461042540966337792521690252624147292596253567491369038187811996679623909771109455287) (510458516908975879295934110506443800163027669807845736485099964536907498303487872286201311931676716335965124622790873729953616826709369159680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G013082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (510458516908975879295934110506443800163027669807845736485099964536907498303487872286201311931676716335965124622790873729953616826709369159680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (510458516908975879295934110506443800163027669807845736485099964536907498303487872286201311931676716335965124622790873729953616826709369159680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((7479109987143307016334748980899112930817400263907383066801847394988057486898461042540966337792521690252624147292596253567491369038187811996679623909771109455287 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 510458516908975879295934110506443800163027669807845736485099964536907498303487872286201311931676716335965124622790873729953616826709369159680000000000000000000000) * (510458516908975879295934110506443800163027669807845736485099964536907498303487872286201311931676716335965124622790873729953616826709369159680000000000000000000000 : Int) = (715124873563678906250607827621501835988940427951681898534315531969410025532322059229009989328484604468389047353277772429333555839111793387399073796809560870868407 : Int) * 510458516908975879295934110506443800163027669807845736485099964536907498303487872286201311931676716335965124622790873729953616826709369159680000000000000000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogP6) / ((1 : Rat) - (q11EdgeS003G013082P01LogY ^ 2))))) + ((q11EdgeS003G013082P01LogK : Rat) * L2.lo)) = N3.frac (715124873563678906250607827621501835988940427951681898534315531969410025532322059229009989328484604468389047353277772429333555839111793387399073796809560870868407) (510458516908975879295934110506443800163027669807845736485099964536907498303487872286201311931676716335965124622790873729953616826709369159680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (624149873172509825793275856255400606619172029483767906365734700301873312953454491468072242345267767313181364671565796681563854217529296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (15468439906332602402907094257771024247364474842661992014699998925360833281923874917763676119141718676847428018872450719089503540203314216960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (102091703381795175859186822101288760032605533961569147297019992907381499660697574457240262386335343267193024924558174745990723365341873831936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((9144887185320784809234339058447600981082815934621924403463712074776190280329169107023954728394959855169175867119925130398926858015664136 : Int) * 15468439906332602402907094257771024247364474842661992014699998925360833281923874917763676119141718676847428018872450719089503540203314216960000000000000000000000 + (5414669180390027398023408546458664597150408670659019796145978870590197620593929747911429908463519423926233420532243761398062945371433 : Int) * 624149873172509825793275856255400606619172029483767906365734700301873312953454491468072242345267767313181364671565796681563854217529296875) * (102091703381795175859186822101288760032605533961569147297019992907381499660697574457240262386335343267193024924558174745990723365341873831936000000000000000000000 : Int) = (1495821997428661403266949867653455767311841706690469426614742161383005950078753517635114359349112929890397501889394042431954669633918713424953575236385100793973 : Int) * 624149873172509825793275856255400606619172029483767906365734700301873312953454491468072242345267767313181364671565796681563854217529296875 * 15468439906332602402907094257771024247364474842661992014699998925360833281923874917763676119141718676847428018872450719089503540203314216960000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogP6) / ((1 : Rat) - (q11EdgeS003G013082P01LogY ^ 2))))) = N3.frac (1495821997428661403266949867653455767311841706690469426614742161383005950078753517635114359349112929890397501889394042431954669633918713424953575236385100793973) (102091703381795175859186822101288760032605533961569147297019992907381499660697574457240262386335343267193024924558174745990723365341873831936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (102091703381795175859186822101288760032605533961569147297019992907381499660697574457240262386335343267193024924558174745990723365341873831936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1115739992649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (102091703381795175859186822101288760032605533961569147297019992907381499660697574457240262386335343267193024924558174745990723365341873831936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1495821997428661403266949867653455767311841706690469426614742161383005950078753517635114359349112929890397501889394042431954669633918713424953575236385100793973 : Int) * 1115739992649 + (1 : Int) * 102091703381795175859186822101288760032605533961569147297019992907381499660697574457240262386335343267193024924558174745990723365341873831936000000000000000000000) * (102091703381795175859186822101288760032605533961569147297019992907381499660697574457240262386335343267193024924558174745990723365341873831936000000000000000000000 : Int) = (1495821997520162742337361898561898290936745135087112583717017776809402818441297550289459241220632718572238531042607542198773652131523051088953575236385100793973 : Int) * 102091703381795175859186822101288760032605533961569147297019992907381499660697574457240262386335343267193024924558174745990723365341873831936000000000000000000000 * 1115739992649 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogP6) / ((1 : Rat) - (q11EdgeS003G013082P01LogY ^ 2))))) + ((q11EdgeS003G013082P01LogUp - q11EdgeS003G013082P01LogDown) / q11EdgeS003G013082P01LogDown)) = N3.frac (1495821997520162742337361898561898290936745135087112583717017776809402818441297550289459241220632718572238531042607542198773652131523051088953575236385100793973) (102091703381795175859186822101288760032605533961569147297019992907381499660697574457240262386335343267193024924558174745990723365341873831936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G013082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (102091703381795175859186822101288760032605533961569147297019992907381499660697574457240262386335343267193024924558174745990723365341873831936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (102091703381795175859186822101288760032605533961569147297019992907381499660697574457240262386335343267193024924558174745990723365341873831936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1495821997520162742337361898561898290936745135087112583717017776809402818441297550289459241220632718572238531042607542198773652131523051088953575236385100793973 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 102091703381795175859186822101288760032605533961569147297019992907381499660697574457240262386335343267193024924558174745990723365341873831936000000000000000000000) * (102091703381795175859186822101288760032605533961569147297019992907381499660697574457240262386335343267193024924558174745990723365341873831936000000000000000000000 : Int) = (143024974712827282589396161033446033254279724316844593197284965759616934722120057173398026838680444423114003697012313463886372595995360515661413856547026800740469 : Int) * 102091703381795175859186822101288760032605533961569147297019992907381499660697574457240262386335343267193024924558174745990723365341873831936000000000000000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogP6) / ((1 : Rat) - (q11EdgeS003G013082P01LogY ^ 2))))) + ((q11EdgeS003G013082P01LogUp - q11EdgeS003G013082P01LogDown) / q11EdgeS003G013082P01LogDown)) + ((q11EdgeS003G013082P01LogK : Rat) * L2.hi)) = N3.frac (143024974712827282589396161033446033254279724316844593197284965759616934722120057173398026838680444423114003697012313463886372595995360515661413856547026800740469) (102091703381795175859186822101288760032605533961569147297019992907381499660697574457240262386335343267193024924558174745990723365341873831936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (510458516908975879295934110506443800163027669807845736485099964536907498303487872286201311931676716335965124622790873729953616826709369159680000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1540356537797 : Int) * 510458516908975879295934110506443800163027669807845736485099964536907498303487872286201311931676716335965124622790873729953616826709369159680000000000000000000000 ≤ (715124873563678906250607827621501835988940427951681898534315531969410025532322059229009989328484604468389047353277772429333555839111793387399073796809560870868407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205316577332273098784123828095423040322046815163153698167069699407918119809896983489723634049053755352602234615879162931991918271096548819868948608278319262072832 rfl
  have hInt114 : (715124873563678906250607827621501835988940427951681898534315531969410025532322059229009989328484604468389047353277772429333555839111793387399073796809560870868407 : Int) * 1099511627776 < ((1540356537797 : Int)+1) * 510458516908975879295934110506443800163027669807845736485099964536907498303487872286201311931676716335965124622790873729953616826709369159680000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305141939576702780511810282411020759840980854644692038318030265128989378493590888796477677882622960983362890006911710797961698555612820339811051391721680737927167 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogP6) / ((1 : Rat) - (q11EdgeS003G013082P01LogY ^ 2))))) + ((q11EdgeS003G013082P01LogK : Rat) * L2.lo))) = N3.frac (1540356537797) 1099511627776 := root129_rdn_cert (1540356537797 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (102091703381795175859186822101288760032605533961569147297019992907381499660697574457240262386335343267193024924558174745990723365341873831936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1540356537799 : Int)-1) * 102091703381795175859186822101288760032605533961569147297019992907381499660697574457240262386335343267193024924558174745990723365341873831936000000000000000000000 < (143024974712827282589396161033446033254279724316844593197284965759616934722120057173398026838680444423114003697012313463886372595995360515661413856547026800740469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39578398574153991202368724386628315948569324558522768488157327224530771930120411279475947501861973155340488020717799663305817124167607168695192375250672307666943 rfl
  have hInt118 : (143024974712827282589396161033446033254279724316844593197284965759616934722120057173398026838680444423114003697012313463886372595995360515661413856547026800740469 : Int) * 1099511627776 ≤ (1540356537799 : Int) * 102091703381795175859186822101288760032605533961569147297019992907381499660697574457240262386335343267193024924558174745990723365341873831936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62513304807641184656818097714660444084036209403046378808862665682850727730577163177764314884473370111852536903840375082684906241174266663240807624749327692333056 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogP6) / ((1 : Rat) - (q11EdgeS003G013082P01LogY ^ 2))))) + ((q11EdgeS003G013082P01LogUp - q11EdgeS003G013082P01LogDown) / q11EdgeS003G013082P01LogDown)) + ((q11EdgeS003G013082P01LogK : Rat) * L2.hi))) = N3.frac (1540356537799) 1099511627776 := root129_rup_cert (1540356537799 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G013082P01LogPositive.lo = N3.frac (1540356537797) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G013082P01LogPositive.hi = N3.frac (1540356537799) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1540356537797 : Int) * 1099511627776 = (1540356537797 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogP6) / ((1 : Rat) - (q11EdgeS003G013082P01LogY ^ 2))))) + ((q11EdgeS003G013082P01LogK : Rat) * L2.lo))) = q11EdgeS003G013082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1540356537799 : Int) * 1099511627776 = (1540356537799 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082P01LogY * q11EdgeS003G013082P01LogP6) / ((1 : Rat) - (q11EdgeS003G013082P01LogY ^ 2))))) + ((q11EdgeS003G013082P01LogUp - q11EdgeS003G013082P01LogDown) / q11EdgeS003G013082P01LogDown)) + ((q11EdgeS003G013082P01LogK : Rat) * L2.hi))) = q11EdgeS003G013082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G013082P01LogValue : QI := ⟨((1540356537797 : Rat) / 1099511627776), ((1540356537799 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G013082P01LogValue_exact : logI q11EdgeS003G013082P01LogArgument = q11EdgeS003G013082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G013082P01LogArgument q11EdgeS003G013082P01LogK q11EdgeS003G013082P01LogPositive q11EdgeS003G013082P01LogValue q11EdgeS003G013082P01LogK_exact q11EdgeS003G013082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P01LogArgument = N3.frac (1628191352634518192040397116115092254345249) (401127354101157395265194067131907006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (401127354101157395265194067131907006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401127354101157395265194067131907006249999 rfl
  have hInt7 : (0 : Int) * 401127354101157395265194067131907006250000 < (1628191352634518192040397116115092254345249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1628191352634518192040397116115092254345248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G013082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082P01LogPositive.lo = N3.frac (1540356537797) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G013082P01LogPositive.hi = N3.frac (1540356537799) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G013082P01LogValue.lo = N3.frac (1540356537797) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G013082P01LogValue.hi = N3.frac (1540356537799) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1540356537797 : Int) * 1099511627776 = (1540356537797 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G013082P01LogPositive.lo = q11EdgeS003G013082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1540356537799 : Int) * 1099511627776 = (1540356537799 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G013082P01LogPositive.hi = q11EdgeS003G013082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G013082P01AtanMagnitude : Rat := ((1265241598544904221807 : Rat) / 165393621237500000000)
def q11EdgeS003G013082P01AtanReduced : Rat := ((165393621237500000000 : Rat) / 1265241598544904221807)
def q11EdgeS003G013082P01AtanRatio : Rat := ((-603667113594904221807 : Rat) / 5226360015417116887228)
def q11EdgeS003G013082P01AtanDown : Rat := ((-126998333209 : Rat) / 1099511627776)
def q11EdgeS003G013082P01AtanUp : Rat := ((-15874791651 : Rat) / 137438953472)
def q11EdgeS003G013082P01AtanIndex : Nat := 1
theorem q11EdgeS003G013082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G013082P01AtanArgument = q11EdgeS003G013082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G013082P01AtanArgument = N3.frac (1265241598544904221807) (165393621237500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (165393621237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165393621237499999999 rfl
  have hInt5 : (0 : Int) * 165393621237500000000 ≤ (1265241598544904221807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1265241598544904221807 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G013082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G013082P01AtanMagnitude = N3.frac (1265241598544904221807) (165393621237500000000) := rfl
  have hInt8 : (165393621237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (165393621237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1265241598544904221807 : Int) * 165393621237500000000 = (1265241598544904221807 : Int) * 165393621237500000000 := rfl
  have hBridge11 : q11EdgeS003G013082P01AtanArgument = q11EdgeS003G013082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G013082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G013082P01AtanMagnitude = q11EdgeS003G013082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G013082P01AtanMagnitude = N3.frac (1265241598544904221807) (165393621237500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (165393621237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165393621237499999999 rfl
  have hInt5 : (1 : Int) * 165393621237500000000 < (1265241598544904221807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099847977307404221806 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G013082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (165393621237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1265241598544904221807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1265241598544904221807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 165393621237500000000 * (1265241598544904221807 : Int) = (165393621237500000000 : Int) * 1 * (1265241598544904221807 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G013082P01AtanMagnitude) = N3.frac (165393621237500000000) (1265241598544904221807) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G013082P01AtanReduced = N3.frac (165393621237500000000) (1265241598544904221807) := rfl
  have hInt14 : (1265241598544904221807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1265241598544904221807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (165393621237500000000 : Int) * 1265241598544904221807 = (165393621237500000000 : Int) * 1265241598544904221807 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G013082P01AtanMagnitude) = q11EdgeS003G013082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G013082P01AtanIndex_exact : atIdx q11EdgeS003G013082P01AtanReduced = q11EdgeS003G013082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G013082P01AtanReduced = N3.frac (165393621237500000000) (1265241598544904221807) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1265241598544904221807 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1265241598544904221806 rfl
  have hInt12 : (1 : Int) * 1265241598544904221807 ≤ (165393621237500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57907371355095778193 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G013082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1265241598544904221807 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1265241598544904221806 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (165393621237500000000 : Int) * 8 < (3 : Int) * 1265241598544904221807 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2472575825734712665420 rfl
  have hBridge25 : q11EdgeS003G013082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G013082P01AtanIndex]
theorem q11EdgeS003G013082P01AtanRatio_exact : (q11EdgeS003G013082P01AtanReduced - (q11EdgeS003G013082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G013082P01AtanReduced * ((q11EdgeS003G013082P01AtanIndex : Rat) / 4)) = q11EdgeS003G013082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G013082P01AtanReduced = N3.frac (165393621237500000000) (1265241598544904221807) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G013082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G013082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G013082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G013082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1265241598544904221807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5060966394179616887228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((165393621237500000000 : Int) * 4 - (1 : Int) * 1265241598544904221807) * (5060966394179616887228 : Int) = (-603667113594904221807 : Int) * 1265241598544904221807 * 4 := rfl
  have hBridge16 : (q11EdgeS003G013082P01AtanReduced - ((q11EdgeS003G013082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-603667113594904221807) (5060966394179616887228) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1265241598544904221807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1265241598544904221807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165393621237500000000 : Int) * (1 : Int) * (1265241598544904221807 : Int) = (41348405309375000000 : Int) * 1265241598544904221807 * 4 := rfl
  have hBridge22 : (q11EdgeS003G013082P01AtanReduced * ((q11EdgeS003G013082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (41348405309375000000) (1265241598544904221807) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1265241598544904221807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1265241598544904221807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1265241598544904221807 + (41348405309375000000 : Int) * 1) * (1265241598544904221807 : Int) = (1306590003854279221807 : Int) * 1 * 1265241598544904221807 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G013082P01AtanReduced * ((q11EdgeS003G013082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1306590003854279221807) (1265241598544904221807) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5060966394179616887228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1265241598544904221807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5226360015417116887228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1306590003854279221807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-603667113594904221807 : Int) * 1265241598544904221807 * (5226360015417116887228 : Int) = (-603667113594904221807 : Int) * 5060966394179616887228 * (1306590003854279221807 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G013082P01AtanReduced - ((q11EdgeS003G013082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082P01AtanReduced * ((q11EdgeS003G013082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-603667113594904221807) (5226360015417116887228) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G013082P01AtanRatio = N3.frac (-603667113594904221807) (5226360015417116887228) := rfl
  have hInt35 : (5226360015417116887228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5226360015417116887228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-603667113594904221807 : Int) * 5226360015417116887228 = (-603667113594904221807 : Int) * 5226360015417116887228 := rfl
  have hBridge38 : ((q11EdgeS003G013082P01AtanReduced - ((q11EdgeS003G013082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082P01AtanReduced * ((q11EdgeS003G013082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G013082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G013082P01AtanDown_exact : rdn q11EdgeS003G013082P01AtanRatio = q11EdgeS003G013082P01AtanDown := by
  have hBridge1 : q11EdgeS003G013082P01AtanRatio = N3.frac (-603667113594904221807) (5226360015417116887228) := rfl
  have hInt2 : 0 < (5226360015417116887228 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-126998333209 : Int) * 5226360015417116887228 ≤ (-603667113594904221807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4564747588453294243420 rfl
  have hInt4 : (-603667113594904221807 : Int) * 1099511627776 < ((-126998333209 : Int)+1) * 5226360015417116887228 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 661612426963822643807 rfl
  have hBridge5 : (rdn q11EdgeS003G013082P01AtanRatio) = N3.frac (-126998333209) 1099511627776 := root129_rdn_cert (-126998333209 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082P01AtanDown = N3.frac (-126998333209) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-126998333209 : Int) * 1099511627776 = (-126998333209 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G013082P01AtanRatio) = q11EdgeS003G013082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G013082P01AtanUp_exact : rup q11EdgeS003G013082P01AtanRatio = q11EdgeS003G013082P01AtanUp := by
  have hBridge1 : q11EdgeS003G013082P01AtanRatio = N3.frac (-603667113594904221807) (5226360015417116887228) := rfl
  have hInt2 : 0 < (5226360015417116887228 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-126998333208 : Int)-1) * 5226360015417116887228 < (-603667113594904221807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4564747588453294243419 rfl
  have hInt4 : (-603667113594904221807 : Int) * 1099511627776 ≤ (-126998333208 : Int) * 5226360015417116887228 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 661612426963822643808 rfl
  have hBridge5 : (rup q11EdgeS003G013082P01AtanRatio) = N3.frac (-126998333208) 1099511627776 := root129_rup_cert (-126998333208 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082P01AtanUp = N3.frac (-15874791651) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-126998333208 : Int) * 137438953472 = (-15874791651 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G013082P01AtanRatio) = q11EdgeS003G013082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G013082P01AtanH0 : Rat := ((809820098819976532778125325354341262303916983664692570011243441094107736686676381390902816289574543763812914998680541034303 : Rat) / (315 * 2 ^ 400))
def q11EdgeS003G013082P01AtanH1 : Rat := ((222500277487281778094008033498749268477873218210147097751823045641392542829048610358853940127421777 : Rat) / (315 * 2 ^ 320))
def q11EdgeS003G013082P01AtanH2 : Rat := ((110261514350796299139805817279811664927881086279465675652888346738555800863 : Rat) / (315 * 2 ^ 240))
def q11EdgeS003G013082P01AtanH3 : Rat := ((13018516807952358407287828138606806216507093492605 : Rat) / (63 * 2 ^ 160))
def q11EdgeS003G013082P01AtanH4 : Rat := ((1195729711456376653784437 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G013082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082P01AtanP1 : Rat := ((16128576637864192237681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G013082P01AtanP2 : Rat := ((260130984363458611238823883541262093996257761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G013082P01AtanP3 : Rat := ((4195542517189094051210179034096116502141930725000059507118652892241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G013082P01AtanP4 : Rat := ((67668129025901948501759593740234341254396658464526537332819128299025697765237072352733121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G013082P01AtanP5 : Rat := ((1091390604935142006300837768674388691941029814851789024050643183888226966763800604958432665026659812173192932401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G013082P01AtanP6 : Rat := ((17602577013541399552163919441667576709672762662302281197948539444543392735251667163058259497073761857543321179819395679211154358002081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G013082P01AtanH6_exact : hsum (-q11EdgeS003G013082P01AtanDown ^ 2) 6 0 = q11EdgeS003G013082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G013082P01AtanDown = N3.frac (-126998333209) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-126998333209 : Int) * (-126998333209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16128576637864192237681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P01AtanDown ^ 2) = (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) := pow_two q11EdgeS003G013082P01AtanDown
  have hBridge8 : (q11EdgeS003G013082P01AtanDown ^ 2) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P01AtanDown ^ 2)) = N3.frac (-16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G013082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G013082P01AtanH5_exact : hsum (-q11EdgeS003G013082P01AtanDown ^ 2) 5 1 = q11EdgeS003G013082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G013082P01AtanDown = N3.frac (-126998333209) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-126998333209 : Int) * (-126998333209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16128576637864192237681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P01AtanDown ^ 2) = (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) := pow_two q11EdgeS003G013082P01AtanDown
  have hBridge8 : (q11EdgeS003G013082P01AtanDown ^ 2) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P01AtanDown ^ 2)) = N3.frac (-16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16128576637864192237681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P01AtanDown ^ 2)) * q11EdgeS003G013082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082P01AtanDown ^ 2)) * q11EdgeS003G013082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082P01AtanDown ^ 2)) * q11EdgeS003G013082P01AtanH6)) = q11EdgeS003G013082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P01AtanDown ^ 2) 5 0 q11EdgeS003G013082P01AtanH6 q11EdgeS003G013082P01AtanH5 q11EdgeS003G013082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3dc0ce45bc495014 : q11EdgeS003G013082P01AtanH4 = N3.frac (1195729711456376653784437) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G013082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P01AtanH4_exact : hsum (-q11EdgeS003G013082P01AtanDown ^ 2) 4 2 = q11EdgeS003G013082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G013082P01AtanDown = N3.frac (-126998333209) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-126998333209 : Int) * (-126998333209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16128576637864192237681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P01AtanDown ^ 2) = (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) := pow_two q11EdgeS003G013082P01AtanDown
  have hBridge8 : (q11EdgeS003G013082P01AtanDown ^ 2) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P01AtanDown ^ 2)) = N3.frac (-16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P01AtanH4 = N3.frac (1195729711456376653784437) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3dc0ce45bc495014
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-16128576637864192237681 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1466234239805835657971 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P01AtanDown ^ 2)) * q11EdgeS003G013082P01AtanH5) = N3.frac (-1466234239805835657971) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1466234239805835657971 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1195729711456376653784437 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082P01AtanDown ^ 2)) * q11EdgeS003G013082P01AtanH5)) = N3.frac (1195729711456376653784437) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1195729711456376653784437 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1195729711456376653784437 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082P01AtanDown ^ 2)) * q11EdgeS003G013082P01AtanH5)) = q11EdgeS003G013082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P01AtanDown ^ 2) 4 1 q11EdgeS003G013082P01AtanH5 q11EdgeS003G013082P01AtanH4 q11EdgeS003G013082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_727210b75196cc1b : q11EdgeS003G013082P01AtanH3 = N3.frac (13018516807952358407287828138606806216507093492605) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G013082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P01AtanH3_exact : hsum (-q11EdgeS003G013082P01AtanDown ^ 2) 3 3 = q11EdgeS003G013082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G013082P01AtanDown = N3.frac (-126998333209) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-126998333209 : Int) * (-126998333209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16128576637864192237681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P01AtanDown ^ 2) = (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) := pow_two q11EdgeS003G013082P01AtanDown
  have hBridge8 : (q11EdgeS003G013082P01AtanDown ^ 2) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P01AtanDown ^ 2)) = N3.frac (-16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P01AtanH3 = N3.frac (13018516807952358407287828138606806216507093492605) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_727210b75196cc1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P01AtanH4 = N3.frac (1195729711456376653784437) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3dc0ce45bc495014
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-16128576637864192237681 : Int) * (1195729711456376653784437 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-19285418289395408077905050834248708628042770597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P01AtanDown ^ 2)) * q11EdgeS003G013082P01AtanH4) = N3.frac (-19285418289395408077905050834248708628042770597) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-19285418289395408077905050834248708628042770597 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13018516807952358407287828138606806216507093492605 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082P01AtanDown ^ 2)) * q11EdgeS003G013082P01AtanH4)) = N3.frac (13018516807952358407287828138606806216507093492605) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13018516807952358407287828138606806216507093492605 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13018516807952358407287828138606806216507093492605 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082P01AtanDown ^ 2)) * q11EdgeS003G013082P01AtanH4)) = q11EdgeS003G013082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P01AtanDown ^ 2) 3 2 q11EdgeS003G013082P01AtanH4 q11EdgeS003G013082P01AtanH3 q11EdgeS003G013082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cc99f9503ee6bab4 : q11EdgeS003G013082P01AtanH2 = N3.frac (110261514350796299139805817279811664927881086279465675652888346738555800863) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G013082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P01AtanH2_exact : hsum (-q11EdgeS003G013082P01AtanDown ^ 2) 2 4 = q11EdgeS003G013082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G013082P01AtanDown = N3.frac (-126998333209) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-126998333209 : Int) * (-126998333209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16128576637864192237681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P01AtanDown ^ 2) = (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) := pow_two q11EdgeS003G013082P01AtanDown
  have hBridge8 : (q11EdgeS003G013082P01AtanDown ^ 2) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P01AtanDown ^ 2)) = N3.frac (-16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P01AtanH2 = N3.frac (110261514350796299139805817279811664927881086279465675652888346738555800863) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc99f9503ee6bab4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P01AtanH3 = N3.frac (13018516807952358407287828138606806216507093492605) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_727210b75196cc1b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-16128576637864192237681 : Int) * (13018516807952358407287828138606806216507093492605 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-209970146048382724788385053398440313850079844739663741754568788575849005 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P01AtanDown ^ 2)) * q11EdgeS003G013082P01AtanH3) = N3.frac (-209970146048382724788385053398440313850079844739663741754568788575849005) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-209970146048382724788385053398440313850079844739663741754568788575849005 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110261514350796299139805817279811664927881086279465675652888346738555800863 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082P01AtanDown ^ 2)) * q11EdgeS003G013082P01AtanH3)) = N3.frac (110261514350796299139805817279811664927881086279465675652888346738555800863) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110261514350796299139805817279811664927881086279465675652888346738555800863 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110261514350796299139805817279811664927881086279465675652888346738555800863 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082P01AtanDown ^ 2)) * q11EdgeS003G013082P01AtanH3)) = q11EdgeS003G013082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P01AtanDown ^ 2) 2 3 q11EdgeS003G013082P01AtanH3 q11EdgeS003G013082P01AtanH2 q11EdgeS003G013082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5f343f61c5453237 : q11EdgeS003G013082P01AtanH1 = N3.frac (222500277487281778094008033498749268477873218210147097751823045641392542829048610358853940127421777) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G013082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P01AtanH1_exact : hsum (-q11EdgeS003G013082P01AtanDown ^ 2) 1 5 = q11EdgeS003G013082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G013082P01AtanDown = N3.frac (-126998333209) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-126998333209 : Int) * (-126998333209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16128576637864192237681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P01AtanDown ^ 2) = (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) := pow_two q11EdgeS003G013082P01AtanDown
  have hBridge8 : (q11EdgeS003G013082P01AtanDown ^ 2) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P01AtanDown ^ 2)) = N3.frac (-16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P01AtanH1 = N3.frac (222500277487281778094008033498749268477873218210147097751823045641392542829048610358853940127421777) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5f343f61c5453237
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P01AtanH2 = N3.frac (110261514350796299139805817279811664927881086279465675652888346738555800863) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc99f9503ee6bab4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-16128576637864192237681 : Int) * (110261514350796299139805817279811664927881086279465675652888346738555800863 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-1778361284413780557469245649053703555410756637301443092616323179940528377918647393557079000918703 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P01AtanDown ^ 2)) * q11EdgeS003G013082P01AtanH2) = N3.frac (-1778361284413780557469245649053703555410756637301443092616323179940528377918647393557079000918703) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-1778361284413780557469245649053703555410756637301443092616323179940528377918647393557079000918703 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (222500277487281778094008033498749268477873218210147097751823045641392542829048610358853940127421777 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082P01AtanDown ^ 2)) * q11EdgeS003G013082P01AtanH2)) = N3.frac (222500277487281778094008033498749268477873218210147097751823045641392542829048610358853940127421777) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (222500277487281778094008033498749268477873218210147097751823045641392542829048610358853940127421777 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (222500277487281778094008033498749268477873218210147097751823045641392542829048610358853940127421777 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082P01AtanDown ^ 2)) * q11EdgeS003G013082P01AtanH2)) = q11EdgeS003G013082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P01AtanDown ^ 2) 1 4 q11EdgeS003G013082P01AtanH2 q11EdgeS003G013082P01AtanH1 q11EdgeS003G013082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fa702c2874e2e72c : q11EdgeS003G013082P01AtanH0 = N3.frac (809820098819976532778125325354341262303916983664692570011243441094107736686676381390902816289574543763812914998680541034303) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G013082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P01AtanH0_exact : hsum (-q11EdgeS003G013082P01AtanDown ^ 2) 0 6 = q11EdgeS003G013082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G013082P01AtanDown = N3.frac (-126998333209) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-126998333209 : Int) * (-126998333209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16128576637864192237681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P01AtanDown ^ 2) = (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) := pow_two q11EdgeS003G013082P01AtanDown
  have hBridge8 : (q11EdgeS003G013082P01AtanDown ^ 2) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P01AtanDown ^ 2)) = N3.frac (-16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P01AtanH0 = N3.frac (809820098819976532778125325354341262303916983664692570011243441094107736686676381390902816289574543763812914998680541034303) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fa702c2874e2e72c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P01AtanH1 = N3.frac (222500277487281778094008033498749268477873218210147097751823045641392542829048610358853940127421777) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5f343f61c5453237
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-16128576637864192237681 : Int) * (222500277487281778094008033498749268477873218210147097751823045641392542829048610358853940127421777 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-3588612777399672963489213826607478109940341076512836530414256216196264248628594917435469993668873138496584172734919379137 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P01AtanDown ^ 2)) * q11EdgeS003G013082P01AtanH1) = N3.frac (-3588612777399672963489213826607478109940341076512836530414256216196264248628594917435469993668873138496584172734919379137) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-3588612777399672963489213826607478109940341076512836530414256216196264248628594917435469993668873138496584172734919379137 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (809820098819976532778125325354341262303916983664692570011243441094107736686676381390902816289574543763812914998680541034303 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082P01AtanDown ^ 2)) * q11EdgeS003G013082P01AtanH1)) = N3.frac (809820098819976532778125325354341262303916983664692570011243441094107736686676381390902816289574543763812914998680541034303) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (809820098819976532778125325354341262303916983664692570011243441094107736686676381390902816289574543763812914998680541034303 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (809820098819976532778125325354341262303916983664692570011243441094107736686676381390902816289574543763812914998680541034303 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082P01AtanDown ^ 2)) * q11EdgeS003G013082P01AtanH1)) = q11EdgeS003G013082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P01AtanDown ^ 2) 0 5 q11EdgeS003G013082P01AtanH1 q11EdgeS003G013082P01AtanH0 q11EdgeS003G013082P01AtanH1_exact hBridge33
theorem q11EdgeS003G013082P01AtanP0_exact : (q11EdgeS003G013082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G013082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G013082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_976eb3fb913dbebc : q11EdgeS003G013082P01AtanP1 = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G013082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P01AtanP1_exact : (q11EdgeS003G013082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G013082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G013082P01AtanP1 = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_976eb3fb913dbebc
  have hBridge2 : q11EdgeS003G013082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082P01AtanDown = N3.frac (-126998333209) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-126998333209 : Int) * (-126998333209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16128576637864192237681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P01AtanDown ^ 2) = (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) := pow_two q11EdgeS003G013082P01AtanDown
  have hBridge10 : (q11EdgeS003G013082P01AtanDown ^ 2) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16128576637864192237681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16128576637864192237681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P01AtanP0 * (q11EdgeS003G013082P01AtanDown ^ 2)) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16128576637864192237681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16128576637864192237681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P01AtanP0 * (q11EdgeS003G013082P01AtanDown ^ 2)) = q11EdgeS003G013082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P01AtanDown ^ 2) 0 q11EdgeS003G013082P01AtanP0 q11EdgeS003G013082P01AtanP1 q11EdgeS003G013082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4686ad6500b3c43f : q11EdgeS003G013082P01AtanP2 = N3.frac (260130984363458611238823883541262093996257761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G013082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P01AtanP2_exact : (q11EdgeS003G013082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G013082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G013082P01AtanP2 = N3.frac (260130984363458611238823883541262093996257761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4686ad6500b3c43f
  have hBridge2 : q11EdgeS003G013082P01AtanP1 = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_976eb3fb913dbebc
  have hBridge3 : q11EdgeS003G013082P01AtanDown = N3.frac (-126998333209) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-126998333209 : Int) * (-126998333209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16128576637864192237681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P01AtanDown ^ 2) = (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) := pow_two q11EdgeS003G013082P01AtanDown
  have hBridge10 : (q11EdgeS003G013082P01AtanDown ^ 2) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16128576637864192237681 : Int) * (16128576637864192237681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (260130984363458611238823883541262093996257761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P01AtanP1 * (q11EdgeS003G013082P01AtanDown ^ 2)) = N3.frac (260130984363458611238823883541262093996257761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (260130984363458611238823883541262093996257761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (260130984363458611238823883541262093996257761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P01AtanP1 * (q11EdgeS003G013082P01AtanDown ^ 2)) = q11EdgeS003G013082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P01AtanDown ^ 2) 1 q11EdgeS003G013082P01AtanP1 q11EdgeS003G013082P01AtanP2 q11EdgeS003G013082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_160d88ae881a6bbc : q11EdgeS003G013082P01AtanP3 = N3.frac (4195542517189094051210179034096116502141930725000059507118652892241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G013082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P01AtanP3_exact : (q11EdgeS003G013082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G013082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G013082P01AtanP3 = N3.frac (4195542517189094051210179034096116502141930725000059507118652892241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_160d88ae881a6bbc
  have hBridge2 : q11EdgeS003G013082P01AtanP2 = N3.frac (260130984363458611238823883541262093996257761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4686ad6500b3c43f
  have hBridge3 : q11EdgeS003G013082P01AtanDown = N3.frac (-126998333209) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-126998333209 : Int) * (-126998333209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16128576637864192237681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P01AtanDown ^ 2) = (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) := pow_two q11EdgeS003G013082P01AtanDown
  have hBridge10 : (q11EdgeS003G013082P01AtanDown ^ 2) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (260130984363458611238823883541262093996257761 : Int) * (16128576637864192237681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4195542517189094051210179034096116502141930725000059507118652892241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P01AtanP2 * (q11EdgeS003G013082P01AtanDown ^ 2)) = N3.frac (4195542517189094051210179034096116502141930725000059507118652892241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4195542517189094051210179034096116502141930725000059507118652892241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4195542517189094051210179034096116502141930725000059507118652892241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P01AtanP2 * (q11EdgeS003G013082P01AtanDown ^ 2)) = q11EdgeS003G013082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P01AtanDown ^ 2) 2 q11EdgeS003G013082P01AtanP2 q11EdgeS003G013082P01AtanP3 q11EdgeS003G013082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_55c9579caa8114f3 : q11EdgeS003G013082P01AtanP4 = N3.frac (67668129025901948501759593740234341254396658464526537332819128299025697765237072352733121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G013082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P01AtanP4_exact : (q11EdgeS003G013082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G013082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G013082P01AtanP4 = N3.frac (67668129025901948501759593740234341254396658464526537332819128299025697765237072352733121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_55c9579caa8114f3
  have hBridge2 : q11EdgeS003G013082P01AtanP3 = N3.frac (4195542517189094051210179034096116502141930725000059507118652892241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_160d88ae881a6bbc
  have hBridge3 : q11EdgeS003G013082P01AtanDown = N3.frac (-126998333209) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-126998333209 : Int) * (-126998333209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16128576637864192237681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P01AtanDown ^ 2) = (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) := pow_two q11EdgeS003G013082P01AtanDown
  have hBridge10 : (q11EdgeS003G013082P01AtanDown ^ 2) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4195542517189094051210179034096116502141930725000059507118652892241 : Int) * (16128576637864192237681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (67668129025901948501759593740234341254396658464526537332819128299025697765237072352733121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P01AtanP3 * (q11EdgeS003G013082P01AtanDown ^ 2)) = N3.frac (67668129025901948501759593740234341254396658464526537332819128299025697765237072352733121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67668129025901948501759593740234341254396658464526537332819128299025697765237072352733121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (67668129025901948501759593740234341254396658464526537332819128299025697765237072352733121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P01AtanP3 * (q11EdgeS003G013082P01AtanDown ^ 2)) = q11EdgeS003G013082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P01AtanDown ^ 2) 3 q11EdgeS003G013082P01AtanP3 q11EdgeS003G013082P01AtanP4 q11EdgeS003G013082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_217715a6b1de85d4 : q11EdgeS003G013082P01AtanP5 = N3.frac (1091390604935142006300837768674388691941029814851789024050643183888226966763800604958432665026659812173192932401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G013082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P01AtanP5_exact : (q11EdgeS003G013082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G013082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G013082P01AtanP5 = N3.frac (1091390604935142006300837768674388691941029814851789024050643183888226966763800604958432665026659812173192932401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_217715a6b1de85d4
  have hBridge2 : q11EdgeS003G013082P01AtanP4 = N3.frac (67668129025901948501759593740234341254396658464526537332819128299025697765237072352733121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_55c9579caa8114f3
  have hBridge3 : q11EdgeS003G013082P01AtanDown = N3.frac (-126998333209) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-126998333209 : Int) * (-126998333209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16128576637864192237681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P01AtanDown ^ 2) = (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) := pow_two q11EdgeS003G013082P01AtanDown
  have hBridge10 : (q11EdgeS003G013082P01AtanDown ^ 2) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67668129025901948501759593740234341254396658464526537332819128299025697765237072352733121 : Int) * (16128576637864192237681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1091390604935142006300837768674388691941029814851789024050643183888226966763800604958432665026659812173192932401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P01AtanP4 * (q11EdgeS003G013082P01AtanDown ^ 2)) = N3.frac (1091390604935142006300837768674388691941029814851789024050643183888226966763800604958432665026659812173192932401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1091390604935142006300837768674388691941029814851789024050643183888226966763800604958432665026659812173192932401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1091390604935142006300837768674388691941029814851789024050643183888226966763800604958432665026659812173192932401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P01AtanP4 * (q11EdgeS003G013082P01AtanDown ^ 2)) = q11EdgeS003G013082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P01AtanDown ^ 2) 4 q11EdgeS003G013082P01AtanP4 q11EdgeS003G013082P01AtanP5 q11EdgeS003G013082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_77815f0e2d7bf8a1 : q11EdgeS003G013082P01AtanP6 = N3.frac (17602577013541399552163919441667576709672762662302281197948539444543392735251667163058259497073761857543321179819395679211154358002081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G013082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P01AtanP6_exact : (q11EdgeS003G013082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G013082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G013082P01AtanP6 = N3.frac (17602577013541399552163919441667576709672762662302281197948539444543392735251667163058259497073761857543321179819395679211154358002081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_77815f0e2d7bf8a1
  have hBridge2 : q11EdgeS003G013082P01AtanP5 = N3.frac (1091390604935142006300837768674388691941029814851789024050643183888226966763800604958432665026659812173192932401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_217715a6b1de85d4
  have hBridge3 : q11EdgeS003G013082P01AtanDown = N3.frac (-126998333209) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-126998333209 : Int) * (-126998333209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16128576637864192237681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P01AtanDown ^ 2) = (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanDown) := pow_two q11EdgeS003G013082P01AtanDown
  have hBridge10 : (q11EdgeS003G013082P01AtanDown ^ 2) = N3.frac (16128576637864192237681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1091390604935142006300837768674388691941029814851789024050643183888226966763800604958432665026659812173192932401 : Int) * (16128576637864192237681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (17602577013541399552163919441667576709672762662302281197948539444543392735251667163058259497073761857543321179819395679211154358002081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P01AtanP5 * (q11EdgeS003G013082P01AtanDown ^ 2)) = N3.frac (17602577013541399552163919441667576709672762662302281197948539444543392735251667163058259497073761857543321179819395679211154358002081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17602577013541399552163919441667576709672762662302281197948539444543392735251667163058259497073761857543321179819395679211154358002081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (17602577013541399552163919441667576709672762662302281197948539444543392735251667163058259497073761857543321179819395679211154358002081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P01AtanP5 * (q11EdgeS003G013082P01AtanDown ^ 2)) = q11EdgeS003G013082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P01AtanDown ^ 2) 5 q11EdgeS003G013082P01AtanP5 q11EdgeS003G013082P01AtanP6 q11EdgeS003G013082P01AtanP5_exact hBridge19
def q11EdgeS003G013082P01AtanSeries : QI := ⟨((-1616328302974549334276987801340493081296049193917497294375353235767082835564436009574159481561163206946598729438709989544913494126123643079849696418932443035811 : Rat) / (4095 * 2 ^ 520)), ((-1616328302960357410260675039850757033044554768643737233680598836302400120706013921316198511424257046412247683524444195321162591315453815594523950012840537769821 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS003G013082P01AtanShifted : QI := ⟨((174237416185676341166693250015866427102709187760379260815832049363055449021625824002374191996029153488030365555004370706256649663189748230516127087742555046651655905499375309 : Rat) / (390529632568359375 * 2 ^ 520)), ((174237416187029788512848808402475589913449211282374649411362820334236321987428247109838578885765287260669919353944500046083513067064902878246740886546909230077796752309918003 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS003G013082P01AtanPositive : QI := ⟨((1931341945491197205121057430494378815261953771802345946760253754817819782938453721309125598177860835601755246645860326718482779247456196704217238384236267510239014132430628557 : Rat) / (390529632568359375 * 2 ^ 520)), ((1931341945492550652473915256150655328551545801228595844619948100378273831060723183492766819015735540525518295958837744820076083137082530597339224515818322035941845139480418611 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS003G013082P01AtanValue : QI := ⟨((792094988471 : Rat) / 549755813888), ((99011873559 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_08697f699f792f42 : q11EdgeS003G013082P01AtanSeries.lo = N3.frac (-1616328302974549334276987801340493081296049193917497294375353235767082835564436009574159481561163206946598729438709989544913494126123643079849696418932443035811) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3583a532c06650a7 : q11EdgeS003G013082P01AtanSeries.hi = N3.frac (-1616328302960357410260675039850757033044554768643737233680598836302400120706013921316198511424257046412247683524444195321162591315453815594523950012840537769821) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P01AtanSeries_exact : atser q11EdgeS003G013082P01AtanRatio = q11EdgeS003G013082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G013082P01AtanRatio q11EdgeS003G013082P01AtanDown q11EdgeS003G013082P01AtanUp q11EdgeS003G013082P01AtanH0 q11EdgeS003G013082P01AtanP6 q11EdgeS003G013082P01AtanSeries
    q11EdgeS003G013082P01AtanDown_exact q11EdgeS003G013082P01AtanUp_exact q11EdgeS003G013082P01AtanH0_exact q11EdgeS003G013082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P01AtanDown = N3.frac (-126998333209) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G013082P01AtanUp = N3.frac (-15874791651) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G013082P01AtanH0 = N3.frac (809820098819976532778125325354341262303916983664692570011243441094107736686676381390902816289574543763812914998680541034303) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fa702c2874e2e72c
  have hBridge7 : q11EdgeS003G013082P01AtanP6 = N3.frac (17602577013541399552163919441667576709672762662302281197948539444543392735251667163058259497073761857543321179819395679211154358002081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_77815f0e2d7bf8a1
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-126998333209 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126998333208 rfl
  have hBridge11 : q11EdgeS003G013082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-126998333209 : Int) * (809820098819976532778125325354341262303916983664692570011243441094107736686676381390902816289574543763812914998680541034303 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-102845802749284687415316870535712167624770520117322836934834455408485257870279360714632242744479900941760865575340025145618809893068327 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanH0) = N3.frac (-102845802749284687415316870535712167624770520117322836934834455408485257870279360714632242744479900941760865575340025145618809893068327) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G013082P01AtanDown) = N3.frac (126998333209) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-126998333209) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (126998333209 : Int) * (17602577013541399552163919441667576709672762662302281197948539444543392735251667163058259497073761857543321179819395679211154358002081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2235497940902814765441916818240332145586589365938639050657884299613001567450841146846836575088962368835401493347210618909473055427080758353407929 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G013082P01AtanDown) * q11EdgeS003G013082P01AtanP6) = N3.frac (2235497940902814765441916818240332145586589365938639050657884299613001567450841146846836575088962368835401493347210618909473055427080758353407929) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2235497940902814765441916818240332145586589365938639050657884299613001567450841146846836575088962368835401493347210618909473055427080758353407929 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2235497940902814765441916818240332145586589365938639050657884299613001567450841146846836575088962368835401493347210618909473055427080758353407929 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G013082P01AtanDown) * q11EdgeS003G013082P01AtanP6) / (13 : Rat)) = N3.frac (2235497940902814765441916818240332145586589365938639050657884299613001567450841146846836575088962368835401493347210618909473055427080758353407929) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-102845802749284687415316870535712167624770520117322836934834455408485257870279360714632242744479900941760865575340025145618809893068327 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2235497940902814765441916818240332145586589365938639050657884299613001567450841146846836575088962368835401493347210618909473055427080758353407929 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1616328302974549334276987801340493081296049193917497294375353235767082835564436009574159481561163206946598729438709989544913494126123643079849696418932443035811 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanH0) - (((-q11EdgeS003G013082P01AtanDown) * q11EdgeS003G013082P01AtanP6) / (13 : Rat))) = N3.frac (-1616328302974549334276987801340493081296049193917497294375353235767082835564436009574159481561163206946598729438709989544913494126123643079849696418932443035811) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-102845802749284687415316870535712167624770520117322836934834455408485257870279360714632242744479900941760865575340025145618809893068327 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2235497940902814765441916818240332145586589365938639050657884299613001567450841146846836575088962368835401493347210618909473055427080758353407929 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1616328302973140970574219028038264673700557784665777743074811893165168368455679818586665451638649699904292683146343686604104751436210675054930635541169796040541 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanH0) + (((-q11EdgeS003G013082P01AtanDown) * q11EdgeS003G013082P01AtanP6) / (13 : Rat))) = N3.frac (-1616328302973140970574219028038264673700557784665777743074811893165168368455679818586665451638649699904292683146343686604104751436210675054930635541169796040541) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-15874791651 : Int) * 1099511627776 - (-126998333209 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G013082P01AtanUp - q11EdgeS003G013082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-1616328302973140970574219028038264673700557784665777743074811893165168368455679818586665451638649699904292683146343686604104751436210675054930635541169796040541 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1616328302960357410260675039850757033044554768643737233680598836302400120706013921316198511424257046412247683524444195321162591315453815594523950012840537769821 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanH0) + (((-q11EdgeS003G013082P01AtanDown) * q11EdgeS003G013082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G013082P01AtanUp - q11EdgeS003G013082P01AtanDown)) = N3.frac (-1616328302960357410260675039850757033044554768643737233680598836302400120706013921316198511424257046412247683524444195321162591315453815594523950012840537769821) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G013082P01AtanSeries.lo = N3.frac (-1616328302974549334276987801340493081296049193917497294375353235767082835564436009574159481561163206946598729438709989544913494126123643079849696418932443035811) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08697f699f792f42
  have hBridge53 : q11EdgeS003G013082P01AtanSeries.hi = N3.frac (-1616328302960357410260675039850757033044554768643737233680598836302400120706013921316198511424257046412247683524444195321162591315453815594523950012840537769821) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3583a532c06650a7
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-1616328302974549334276987801340493081296049193917497294375353235767082835564436009574159481561163206946598729438709989544913494126123643079849696418932443035811 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-1616328302974549334276987801340493081296049193917497294375353235767082835564436009574159481561163206946598729438709989544913494126123643079849696418932443035811 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanH0) - (((-q11EdgeS003G013082P01AtanDown) * q11EdgeS003G013082P01AtanP6) / (13 : Rat))) = q11EdgeS003G013082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-1616328302960357410260675039850757033044554768643737233680598836302400120706013921316198511424257046412247683524444195321162591315453815594523950012840537769821 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-1616328302960357410260675039850757033044554768643737233680598836302400120706013921316198511424257046412247683524444195321162591315453815594523950012840537769821 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G013082P01AtanDown * q11EdgeS003G013082P01AtanH0) + (((-q11EdgeS003G013082P01AtanDown) * q11EdgeS003G013082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G013082P01AtanUp - q11EdgeS003G013082P01AtanDown)) = q11EdgeS003G013082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7d3b16f094f16514 : q11EdgeS003G013082P01AtanShifted.lo = N3.frac (174237416185676341166693250015866427102709187760379260815832049363055449021625824002374191996029153488030365555004370706256649663189748230516127087742555046651655905499375309) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_42851895476f8c43 : q11EdgeS003G013082P01AtanShifted.hi = N3.frac (174237416187029788512848808402475589913449211282374649411362820334236321987428247109838578885765287260669919353944500046083513067064902878246740886546909230077796752309918003) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P01AtanShifted_exact : atanS q11EdgeS003G013082P01AtanReduced = q11EdgeS003G013082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G013082P01AtanReduced q11EdgeS003G013082P01AtanRatio q11EdgeS003G013082P01AtanIndex q11EdgeS003G013082P01AtanSeries q11EdgeS003G013082P01AtanShifted
    q11EdgeS003G013082P01AtanIndex_exact q11EdgeS003G013082P01AtanRatio_exact q11EdgeS003G013082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G013082P01AtanSeries.lo = N3.frac (-1616328302974549334276987801340493081296049193917497294375353235767082835564436009574159481561163206946598729438709989544913494126123643079849696418932443035811) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08697f699f792f42
  have hBridge9 : q11EdgeS003G013082P01AtanSeries.hi = N3.frac (-1616328302960357410260675039850757033044554768643737233680598836302400120706013921316198511424257046412247683524444195321162591315453815594523950012840537769821) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3583a532c06650a7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-1616328302974549334276987801340493081296049193917497294375353235767082835564436009574159481561163206946598729438709989544913494126123643079849696418932443035811 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (174237416185676341166693250015866427102709187760379260815832049363055449021625824002374191996029153488030365555004370706256649663189748230516127087742555046651655905499375309 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G013082P01AtanSeries.lo) = N3.frac (174237416185676341166693250015866427102709187760379260815832049363055449021625824002374191996029153488030365555004370706256649663189748230516127087742555046651655905499375309) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-1616328302960357410260675039850757033044554768643737233680598836302400120706013921316198511424257046412247683524444195321162591315453815594523950012840537769821 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (174237416187029788512848808402475589913449211282374649411362820334236321987428247109838578885765287260669919353944500046083513067064902878246740886546909230077796752309918003 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G013082P01AtanSeries.hi) = N3.frac (174237416187029788512848808402475589913449211282374649411362820334236321987428247109838578885765287260669919353944500046083513067064902878246740886546909230077796752309918003) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G013082P01AtanShifted.lo = N3.frac (174237416185676341166693250015866427102709187760379260815832049363055449021625824002374191996029153488030365555004370706256649663189748230516127087742555046651655905499375309) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d3b16f094f16514
  have hBridge21 : q11EdgeS003G013082P01AtanShifted.hi = N3.frac (174237416187029788512848808402475589913449211282374649411362820334236321987428247109838578885765287260669919353944500046083513067064902878246740886546909230077796752309918003) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42851895476f8c43
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (174237416185676341166693250015866427102709187760379260815832049363055449021625824002374191996029153488030365555004370706256649663189748230516127087742555046651655905499375309 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (174237416185676341166693250015866427102709187760379260815832049363055449021625824002374191996029153488030365555004370706256649663189748230516127087742555046651655905499375309 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G013082P01AtanSeries.lo) = q11EdgeS003G013082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (174237416187029788512848808402475589913449211282374649411362820334236321987428247109838578885765287260669919353944500046083513067064902878246740886546909230077796752309918003 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (174237416187029788512848808402475589913449211282374649411362820334236321987428247109838578885765287260669919353944500046083513067064902878246740886546909230077796752309918003 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G013082P01AtanSeries.hi) = q11EdgeS003G013082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G013082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_87faa28c0a2ecfbb : q11EdgeS003G013082P01AtanPositive.lo = N3.frac (1931341945491197205121057430494378815261953771802345946760253754817819782938453721309125598177860835601755246645860326718482779247456196704217238384236267510239014132430628557) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e959484c58ed52b : q11EdgeS003G013082P01AtanPositive.hi = N3.frac (1931341945492550652473915256150655328551545801228595844619948100378273831060723183492766819015735540525518295958837744820076083137082530597339224515818322035941845139480418611) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P01AtanPositive_exact : atanP q11EdgeS003G013082P01AtanMagnitude = q11EdgeS003G013082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G013082P01AtanMagnitude q11EdgeS003G013082P01AtanReduced q11EdgeS003G013082P01AtanShifted q11EdgeS003G013082P01AtanPositive
    q11EdgeS003G013082P01AtanReduced_exact q11EdgeS003G013082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P01AtanMagnitude = N3.frac (1265241598544904221807) (165393621237500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (165393621237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165393621237499999999 rfl
  have hInt7 : (1 : Int) * 165393621237500000000 < (1265241598544904221807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099847977307404221806 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G013082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G013082P01AtanShifted.lo = N3.frac (174237416185676341166693250015866427102709187760379260815832049363055449021625824002374191996029153488030365555004370706256649663189748230516127087742555046651655905499375309) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d3b16f094f16514
  have hBridge24 : q11EdgeS003G013082P01AtanShifted.hi = N3.frac (174237416187029788512848808402475589913449211282374649411362820334236321987428247109838578885765287260669919353944500046083513067064902878246740886546909230077796752309918003) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42851895476f8c43
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (174237416187029788512848808402475589913449211282374649411362820334236321987428247109838578885765287260669919353944500046083513067064902878246740886546909230077796752309918003 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1931341945491197205121057430494378815261953771802345946760253754817819782938453721309125598177860835601755246645860326718482779247456196704217238384236267510239014132430628557 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082P01AtanShifted.hi) = N3.frac (1931341945491197205121057430494378815261953771802345946760253754817819782938453721309125598177860835601755246645860326718482779247456196704217238384236267510239014132430628557) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (174237416185676341166693250015866427102709187760379260815832049363055449021625824002374191996029153488030365555004370706256649663189748230516127087742555046651655905499375309 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1931341945492550652473915256150655328551545801228595844619948100378273831060723183492766819015735540525518295958837744820076083137082530597339224515818322035941845139480418611 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082P01AtanShifted.lo) = N3.frac (1931341945492550652473915256150655328551545801228595844619948100378273831060723183492766819015735540525518295958837744820076083137082530597339224515818322035941845139480418611) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G013082P01AtanPositive.lo = N3.frac (1931341945491197205121057430494378815261953771802345946760253754817819782938453721309125598177860835601755246645860326718482779247456196704217238384236267510239014132430628557) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87faa28c0a2ecfbb
  have hBridge46 : q11EdgeS003G013082P01AtanPositive.hi = N3.frac (1931341945492550652473915256150655328551545801228595844619948100378273831060723183492766819015735540525518295958837744820076083137082530597339224515818322035941845139480418611) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e959484c58ed52b
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1931341945491197205121057430494378815261953771802345946760253754817819782938453721309125598177860835601755246645860326718482779247456196704217238384236267510239014132430628557 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1931341945491197205121057430494378815261953771802345946760253754817819782938453721309125598177860835601755246645860326718482779247456196704217238384236267510239014132430628557 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082P01AtanShifted.hi) = q11EdgeS003G013082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1931341945492550652473915256150655328551545801228595844619948100378273831060723183492766819015735540525518295958837744820076083137082530597339224515818322035941845139480418611 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1931341945492550652473915256150655328551545801228595844619948100378273831060723183492766819015735540525518295958837744820076083137082530597339224515818322035941845139480418611 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082P01AtanShifted.lo) = q11EdgeS003G013082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G013082P01AtanValue_exact : atanI q11EdgeS003G013082P01AtanArgument = q11EdgeS003G013082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G013082P01AtanArgument q11EdgeS003G013082P01AtanMagnitude q11EdgeS003G013082P01AtanPositive q11EdgeS003G013082P01AtanValue
    q11EdgeS003G013082P01AtanMagnitude_exact q11EdgeS003G013082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P01AtanArgument = N3.frac (1265241598544904221807) (165393621237500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (165393621237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165393621237499999999 rfl
  have hInt7 : (0 : Int) * 165393621237500000000 ≤ (1265241598544904221807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1265241598544904221807 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G013082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082P01AtanPositive.lo = N3.frac (1931341945491197205121057430494378815261953771802345946760253754817819782938453721309125598177860835601755246645860326718482779247456196704217238384236267510239014132430628557) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87faa28c0a2ecfbb
  have hBridge10 : q11EdgeS003G013082P01AtanPositive.hi = N3.frac (1931341945492550652473915256150655328551545801228595844619948100378273831060723183492766819015735540525518295958837744820076083137082530597339224515818322035941845139480418611) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e959484c58ed52b
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1584189976942 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (1931341945491197205121057430494378815261953771802345946760253754817819782938453721309125598177860835601755246645860326718482779247456196704217238384236267510239014132430628557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 404652661117240118974653407677460377066546925313264324238721106833072397209992980334882751890826860023066381004765989626663936892883633072734540390606551570268836105899999232 rfl
  have hInt13 : (1931341945491197205121057430494378815261953771802345946760253754817819782938453721309125598177860835601755246645860326718482779247456196704217238384236267510239014132430628557 : Int) * 1099511627776 < ((1584189976942 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 935800792816229976795747773173441475766167992541370707054686708402294392417721249889816350916630892330221716145469859451610529662656435382603491657242920429731163894100000767 rfl
  have hBridge14 : (rdn q11EdgeS003G013082P01AtanPositive.lo) = N3.frac (1584189976942) 1099511627776 := root129_rdn_cert (1584189976942 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1584189976944 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1931341945492550652473915256150655328551545801228595844619948100378273831060723183492766819015735540525518295958837744820076083137082530597339224515818322035941845139480418611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 552330309233596156036856825023587277645148546524897641943182756162838248413712912333691052145761441102937741867111439373272089559177746687278602008664430583028829858494939135 rfl
  have hInt17 : (1931341945492550652473915256150655328551545801228595844619948100378273831060723183492766819015735540525518295958837744820076083137082530597339224515818322035941845139480418611 : Int) * 1099511627776 ≤ (1584189976944 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 788123144699873939733544355827314575187566371329737389350225059072528541214001317891008050661696311250350355283124409705002376996362321768059430039185041416971170141505060864 rfl
  have hBridge18 : (rup q11EdgeS003G013082P01AtanPositive.hi) = N3.frac (1584189976944) 1099511627776 := root129_rup_cert (1584189976944 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G013082P01AtanValue.lo = N3.frac (792094988471) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G013082P01AtanValue.hi = N3.frac (99011873559) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1584189976942 : Int) * 549755813888 = (792094988471 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G013082P01AtanPositive.lo) = q11EdgeS003G013082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1584189976944 : Int) * 68719476736 = (99011873559 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G013082P01AtanPositive.hi) = q11EdgeS003G013082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G013082P01 : EV := ⟨⟨((-244212973917 : Rat) / 1099511627776), ((-244212973913 : Rat) / 1099511627776)⟩, ⟨((1540356537797 : Rat) / 2199023255552), ((1540356537799 : Rat) / 2199023255552)⟩, ⟨((792094988471 : Rat) / 549755813888), ((99011873559 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS003G013082P01AtU_exact : edge q11EdgeS003G013082P01U q11EdgeS003G013082Y = q11EdgeS003G013082P01 := by
  refine q11Edge082_exact q11EdgeS003G013082P01U q11EdgeS003G013082Y q11EdgeS003G013082P01LogArgument q11EdgeS003G013082P01AtanArgument q11EdgeS003G013082P01LogValue q11EdgeS003G013082P01AtanValue q11EdgeS003G013082P01
    q11EdgeS003G013082P01LogArgument_exact q11EdgeS003G013082P01AtanArgument_exact q11EdgeS003G013082P01LogValue_exact q11EdgeS003G013082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P01U = N3.frac (1265241598544904221807) (633346156616709402500) := rfl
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
  have hInt17 : 0 < (633346156616709402500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633346156616709402499 rfl
  have hInt18 : (0 : Int) * 633346156616709402500 ≤ (1265241598544904221807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1265241598544904221807 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G013082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (253338462646683761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253338462646683760 rfl
  have hInt22 : (0 : Int) * 253338462646683761 ≤ (66157448495000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66157448495000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G013082P01LogValue.lo = N3.frac (1540356537797) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G013082P01LogValue.hi = N3.frac (1540356537799) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1540356537797 : Int) * (2199023255552 : Int) = (1540356537797 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P01LogValue.lo) = N3.frac (1540356537797) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1540356537799 : Int) * (2199023255552 : Int) = (1540356537799 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P01LogValue.hi) = N3.frac (1540356537799) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G013082P01AtanValue.lo = N3.frac (792094988471) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G013082P01AtanValue.hi = N3.frac (99011873559) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1540356537797 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-658666717755 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P01LogValue.lo) - (1 : Rat)) = N3.frac (-658666717755) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (633346156616709402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (278548585442924635225415745536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1265241598544904221807 : Int) * (-658666717755 : Int) * (278548585442924635225415745536000 : Int) = (-166674506176132289551691837016657 : Int) * 633346156616709402500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P01LogValue.lo) - (1 : Rat))) = N3.frac (-166674506176132289551691837016657) (278548585442924635225415745536000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2176160823772848712698560512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (66157448495000000 : Int) * (792094988471 : Int) * (2176160823772848712698560512 : Int) = (818796615670590645330390625 : Int) * 253338462646683761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G013082Y * q11EdgeS003G013082P01AtanValue.lo) = N3.frac (818796615670590645330390625) (2176160823772848712698560512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (278548585442924635225415745536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2176160823772848712698560512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (278548585442924635225415745536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-166674506176132289551691837016657 : Int) * 2176160823772848712698560512 + (818796615670590645330390625 : Int) * 278548585442924635225415745536000) * (278548585442924635225415745536000 : Int) = (-61868539370296686949401837016657 : Int) * 278548585442924635225415745536000 * 2176160823772848712698560512 := rfl
  have hBridge57 : ((q11EdgeS003G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P01AtanValue.lo)) = N3.frac (-61868539370296686949401837016657) (278548585442924635225415745536000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1540356537799 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-658666717753 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P01LogValue.hi) - (1 : Rat)) = N3.frac (-658666717753) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (633346156616709402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1265241598544904221807 : Int) * (-658666717753 : Int) * (1392742927214623176127078727680000 : Int) = (-833372530878130964561369376639671 : Int) * 633346156616709402500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P01LogValue.hi) - (1 : Rat))) = N3.frac (-833372530878130964561369376639671) (1392742927214623176127078727680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (272020102971606089087320064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (66157448495000000 : Int) * (99011873559 : Int) * (272020102971606089087320064 : Int) = (102349576958953044432890625 : Int) * 253338462646683761 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS003G013082Y * q11EdgeS003G013082P01AtanValue.hi) = N3.frac (102349576958953044432890625) (272020102971606089087320064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (272020102971606089087320064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-833372530878130964561369376639671 : Int) * 272020102971606089087320064 + (102349576958953044432890625 : Int) * 1392742927214623176127078727680000) * (1392742927214623176127078727680000 : Int) = (-309342696848291377064969376639671 : Int) * 1392742927214623176127078727680000 * 272020102971606089087320064 := rfl
  have hBridge77 : ((q11EdgeS003G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P01AtanValue.hi)) = N3.frac (-309342696848291377064969376639671) (1392742927214623176127078727680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (278548585442924635225415745536000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-244212973917 : Int) * 278548585442924635225415745536000 ≤ (-61868539370296686949401837016657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231747542704485312355087488647168 rfl
  have hInt80 : (-61868539370296686949401837016657 : Int) * 1099511627776 < ((-244212973917 : Int)+1) * 278548585442924635225415745536000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46801042738439322870328256888831 rfl
  have hBridge81 : (rdn ((q11EdgeS003G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P01AtanValue.lo))) = N3.frac (-244212973917) 1099511627776 := root129_rdn_cert (-244212973917 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1392742927214623176127078727680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-244212973913 : Int)-1) * 1392742927214623176127078727680000 < (-309342696848291377064969376639671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 490213469813032255263459512418303 rfl
  have hInt84 : (-309342696848291377064969376639671 : Int) * 1099511627776 ≤ (-244212973913 : Int) * 1392742927214623176127078727680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 902529457401590920863619215261696 rfl
  have hBridge85 : (rup ((q11EdgeS003G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P01AtanValue.hi))) = N3.frac (-244212973913) 1099511627776 := root129_rup_cert (-244212973913 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G013082P01.g.lo = N3.frac (-244212973917) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-244212973917 : Int) * 1099511627776 = (-244212973917 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P01AtanValue.lo))) = q11EdgeS003G013082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G013082P01.g.hi = N3.frac (-244212973913) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-244212973913 : Int) * 1099511627776 = (-244212973913 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P01AtanValue.hi))) = q11EdgeS003G013082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G013082P01.l.lo = N3.frac (1540356537797) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1540356537797 : Int) * 2199023255552 = (1540356537797 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P01LogValue.lo) = q11EdgeS003G013082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G013082P01.l.hi = N3.frac (1540356537799) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1540356537799 : Int) * 2199023255552 = (1540356537799 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P01LogValue.hi) = q11EdgeS003G013082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G013082P01.a.lo = N3.frac (792094988471) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (792094988471 : Int) * 549755813888 = (792094988471 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G013082P01AtanValue.lo = q11EdgeS003G013082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G013082P01.a.hi = N3.frac (99011873559) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (99011873559 : Int) * 68719476736 = (99011873559 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS003G013082P01AtanValue.hi = q11EdgeS003G013082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G013082P01_exact : edge (q11EdgeS003G013082X - pinnedEdge 1) q11EdgeS003G013082Y = q11EdgeS003G013082P01 := by
  rw [q11EdgeS003G013082P01U_exact]
  exact q11EdgeS003G013082P01AtU_exact

end Li2Lean.P0.Q11Data
end
