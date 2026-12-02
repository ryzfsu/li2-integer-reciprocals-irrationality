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
def q11EdgeS003G013082F00U : Rat := ((3638838971169049897989 : Rat) / 1266692313233418805000)
def q11EdgeS003G013082F00LogArgument : Rat := ((13350569257882843998846098326648091306244121 : Rat) / 1604509416404629581060776268527628025000000)
def q11EdgeS003G013082F00AtanArgument : Rat := ((3638838971169049897989 : Rat) / 330787242475000000000)
theorem q11EdgeS003G013082F00U_exact : q11EdgeS003G013082X + frequencyEdge 0 = q11EdgeS003G013082F00U := by
  have hBridge1 : q11EdgeS003G013082X = N3.frac (3005492814552340495489) (1266692313233418805000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3005492814552340495489 : Int) * 2 + (1 : Int) * 1266692313233418805000) * (1266692313233418805000 : Int) = (3638838971169049897989 : Int) * 1266692313233418805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G013082X + frequencyEdge 0) = N3.frac (3638838971169049897989) (1266692313233418805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G013082F00U = N3.frac (3638838971169049897989) (1266692313233418805000) := rfl
  have hInt9 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3638838971169049897989 : Int) * 1266692313233418805000 = (3638838971169049897989 : Int) * 1266692313233418805000 := rfl
  have hBridge12 : (q11EdgeS003G013082X + frequencyEdge 0) = q11EdgeS003G013082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G013082F00LogArgument_exact : q11EdgeS003G013082F00U ^ 2 + q11EdgeS003G013082Y ^ 2 = q11EdgeS003G013082F00LogArgument := by
  have hBridge1 : q11EdgeS003G013082F00U = N3.frac (3638838971169049897989) (1266692313233418805000) := rfl
  have hInt2 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3638838971169049897989 : Int) * (3638838971169049897989 : Int) * (1604509416404629581060776268527628025000000 : Int) = (13241149058098629554720473326648091306244121 : Int) * 1266692313233418805000 * 1266692313233418805000 := rfl
  have hBridge6 : (q11EdgeS003G013082F00U * q11EdgeS003G013082F00U) = N3.frac (13241149058098629554720473326648091306244121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F00U ^ 2) = (q11EdgeS003G013082F00U * q11EdgeS003G013082F00U) := pow_two q11EdgeS003G013082F00U
  have hBridge8 : (q11EdgeS003G013082F00U ^ 2) = N3.frac (13241149058098629554720473326648091306244121) (1604509416404629581060776268527628025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13241149058098629554720473326648091306244121 : Int) * 64180376656185183242431050741105121 + (4376807991368577765025000000000000 : Int) * 1604509416404629581060776268527628025000000) * (1604509416404629581060776268527628025000000 : Int) = (13350569257882843998846098326648091306244121 : Int) * 1604509416404629581060776268527628025000000 * 64180376656185183242431050741105121 := rfl
  have hBridge21 : ((q11EdgeS003G013082F00U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = N3.frac (13350569257882843998846098326648091306244121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G013082F00LogArgument = N3.frac (13350569257882843998846098326648091306244121) (1604509416404629581060776268527628025000000) := rfl
  have hInt23 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13350569257882843998846098326648091306244121 : Int) * 1604509416404629581060776268527628025000000 = (13350569257882843998846098326648091306244121 : Int) * 1604509416404629581060776268527628025000000 := rfl
  have hBridge26 : ((q11EdgeS003G013082F00U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = q11EdgeS003G013082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G013082F00AtanArgument_exact : q11EdgeS003G013082F00U / q11EdgeS003G013082Y = q11EdgeS003G013082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G013082F00U = N3.frac (3638838971169049897989) (1266692313233418805000) := rfl
  have hBridge2 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (66157448495000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3638838971169049897989 : Int) * 253338462646683761 * (330787242475000000000 : Int) = (3638838971169049897989 : Int) * 1266692313233418805000 * (66157448495000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G013082F00U / q11EdgeS003G013082Y) = N3.frac (3638838971169049897989) (330787242475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G013082F00AtanArgument = N3.frac (3638838971169049897989) (330787242475000000000) := rfl
  have hInt10 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3638838971169049897989 : Int) * 330787242475000000000 = (3638838971169049897989 : Int) * 330787242475000000000 := rfl
  have hBridge13 : (q11EdgeS003G013082F00U / q11EdgeS003G013082Y) = q11EdgeS003G013082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G013082F00LogK : Int := 3
def q11EdgeS003G013082F00LogDown : Rat := ((1143582111951 : Rat) / 1099511627776)
def q11EdgeS003G013082F00LogUp : Rat := ((71473881997 : Rat) / 68719476736)
def q11EdgeS003G013082F00LogY : Rat := ((44070484175 : Rat) / 2243093739727)
theorem q11EdgeS003G013082F00LogK_exact : logRed q11EdgeS003G013082F00LogArgument = q11EdgeS003G013082F00LogK := by
  have hBridge1 : q11EdgeS003G013082F00LogArgument = N3.frac (13350569257882843998846098326648091306244121) (1604509416404629581060776268527628025000000) := rfl
  have hInt2 : (1604509416404629581060776268527628025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-617794703226893056473012887102682493037719 : Int) * 13350569257882843998846098326648091306244121 + (5140456570872397231793451106274587798292555 : Int) * 1604509416404629581060776268527628025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G013082F00LogArgument.num = (13350569257882843998846098326648091306244121 : Int) ∧ q11EdgeS003G013082F00LogArgument.den = (1604509416404629581060776268527628025000000 : Nat) := N3.canonical hInt2 (-617794703226893056473012887102682493037719) (5140456570872397231793451106274587798292555) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13350569257882843998846098326648091306244121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13350569257882843998846098326648091306244121 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13350569257882843998846098326648091306244121 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1604509416404629581060776268527628025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1604509416404629581060776268527628025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1604509416404629581060776268527628025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12836075331237036648486210148221024200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13350569257882843998846098326648091306244121 : Int) * 1 * (12836075331237036648486210148221024200000000 : Int) = (13350569257882843998846098326648091306244121 : Int) * 1604509416404629581060776268527628025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G013082F00LogArgument / pow2z (3 : Int)) = N3.frac (13350569257882843998846098326648091306244121) (12836075331237036648486210148221024200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12836075331237036648486210148221024200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12836075331237036648486210148221024199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13350569257882843998846098326648091306244121 : Int) * 3 ≤ (4 : Int) * 12836075331237036648486210148221024200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11292593551299614597406545612939822881267637 rfl
  have hBridge42 : (q11EdgeS003G013082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12836075331237036648486210148221024200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12836075331237036648486210148221024199999999 rfl
  have hInt45 : (2 : Int) * 12836075331237036648486210148221024200000000 ≤ (13350569257882843998846098326648091306244121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14379557111174458699565874683502225518732363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G013082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G013082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G013082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13350569257882843998846098326648091306244121 : Int) - (Nat.log2 1604509416404629581060776268527628025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G013082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G013082F00LogDown_exact : rdn (q11EdgeS003G013082F00LogArgument / pow2z q11EdgeS003G013082F00LogK) = q11EdgeS003G013082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G013082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G013082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F00LogArgument = N3.frac (13350569257882843998846098326648091306244121) (1604509416404629581060776268527628025000000) := rfl
  have hInt10 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12836075331237036648486210148221024200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13350569257882843998846098326648091306244121 : Int) * 1 * (12836075331237036648486210148221024200000000 : Int) = (13350569257882843998846098326648091306244121 : Int) * 1604509416404629581060776268527628025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F00LogArgument / pow2z q11EdgeS003G013082F00LogK) = N3.frac (13350569257882843998846098326648091306244121) (12836075331237036648486210148221024200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12836075331237036648486210148221024200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1143582111951 : Int) * 12836075331237036648486210148221024200000000 ≤ (13350569257882843998846098326648091306244121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12807872808899628436785029875667379340304896 rfl
  have hInt18 : (13350569257882843998846098326648091306244121 : Int) * 1099511627776 < ((1143582111951 : Int)+1) * 12836075331237036648486210148221024200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28202522337408211701180272553644859695103 rfl
  have hBridge19 : (rdn (q11EdgeS003G013082F00LogArgument / pow2z q11EdgeS003G013082F00LogK)) = N3.frac (1143582111951) 1099511627776 := root129_rdn_cert (1143582111951 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082F00LogDown = N3.frac (1143582111951) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1143582111951 : Int) * 1099511627776 = (1143582111951 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G013082F00LogArgument / pow2z q11EdgeS003G013082F00LogK)) = q11EdgeS003G013082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082F00LogUp_exact : rup (q11EdgeS003G013082F00LogArgument / pow2z q11EdgeS003G013082F00LogK) = q11EdgeS003G013082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G013082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G013082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F00LogArgument = N3.frac (13350569257882843998846098326648091306244121) (1604509416404629581060776268527628025000000) := rfl
  have hInt10 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12836075331237036648486210148221024200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13350569257882843998846098326648091306244121 : Int) * 1 * (12836075331237036648486210148221024200000000 : Int) = (13350569257882843998846098326648091306244121 : Int) * 1604509416404629581060776268527628025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F00LogArgument / pow2z q11EdgeS003G013082F00LogK) = N3.frac (13350569257882843998846098326648091306244121) (12836075331237036648486210148221024200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12836075331237036648486210148221024200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1143582111952 : Int)-1) * 12836075331237036648486210148221024200000000 < (13350569257882843998846098326648091306244121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12807872808899628436785029875667379340304895 rfl
  have hInt18 : (13350569257882843998846098326648091306244121 : Int) * 1099511627776 ≤ (1143582111952 : Int) * 12836075331237036648486210148221024200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28202522337408211701180272553644859695104 rfl
  have hBridge19 : (rup (q11EdgeS003G013082F00LogArgument / pow2z q11EdgeS003G013082F00LogK)) = N3.frac (1143582111952) 1099511627776 := root129_rup_cert (1143582111952 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082F00LogUp = N3.frac (71473881997) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1143582111952 : Int) * 68719476736 = (71473881997 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G013082F00LogArgument / pow2z q11EdgeS003G013082F00LogK)) = q11EdgeS003G013082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082F00LogY_exact : logCoordinate q11EdgeS003G013082F00LogDown = q11EdgeS003G013082F00LogY := by
  have hBridge1 : q11EdgeS003G013082F00LogDown = N3.frac (1143582111951) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1143582111951 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (44070484175 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G013082F00LogDown - (1 : Rat)) = N3.frac (44070484175) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1143582111951 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2243093739727 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G013082F00LogDown + (1 : Rat)) = N3.frac (2243093739727) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44070484175 : Int) * 1099511627776 * (2243093739727 : Int) = (44070484175 : Int) * 1099511627776 * (2243093739727 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G013082F00LogDown - (1 : Rat)) / (q11EdgeS003G013082F00LogDown + (1 : Rat))) = N3.frac (44070484175) (2243093739727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G013082F00LogDown = ((q11EdgeS003G013082F00LogDown - (1 : Rat)) / (q11EdgeS003G013082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G013082F00LogDown = N3.frac (44070484175) (2243093739727) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G013082F00LogY = N3.frac (44070484175) (2243093739727) := rfl
  have hInt23 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44070484175 : Int) * 2243093739727 = (44070484175 : Int) * 2243093739727 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G013082F00LogDown = q11EdgeS003G013082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G013082F00LogH0 : Rat := ((2234927080310597691587787206828870444340283774957070361511150135023262323910340676159002395679347467330086202843175409114843132 : Rat) / 2234639481151589895310068718842498909582501344671639608180428473801462632182194600276126520475589666878176472515413410315668757)
def q11EdgeS003G013082F00LogH1 : Rat := ((148078486896933472123283069560838246024184255165981549352111614736418521171485832570643136265729539911 : Rat) / 444132568021799062410253282357267395598739722341699866561099717584785476431409755920157731267691271733)
def q11EdgeS003G013082F00LogH2 : Rat := ((88295290286844918462247607514101077089310504960772160093916170735229746393952 : Rat) / 441354723304150258761438265955160792309276641574564812698594682186726638985385)
def q11EdgeS003G013082F00LogH3 : Rat := ((2507005566551295942424738439685895434496451717939759 : Rat) / 17543770109047449275696139744708912409519985322525813)
def q11EdgeS003G013082F00LogH4 : Rat := ((55363644645405812927255444 : Rat) / 498115482995043383385418371)
def q11EdgeS003G013082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082F00LogP1 : Rat := ((1942207575418925430625 : Rat) / 5031469525202458418034529)
def q11EdgeS003G013082F00LogP2 : Rat := ((3772170266014660914615522485174341687890625 : Rat) / 25315685583041052345881875533490494097431436251841)
def q11EdgeS003G013082F00LogP3 : Rat := ((7326337666423697542503708609507095735270488916284844426025390625 : Rat) / 127375100520678285356836440391099795760252999011418416363230788509877817889)
def q11EdgeS003G013082F00LogP4 : Rat := ((14229268515805117688370292423675518723189818297053256272031958840542802099761962890625 : Rat) / 640883936539392586450581937023473875322856742195815103262770155245000687491211769004556610775889281)
def q11EdgeS003G013082F00LogP5 : Rat := ((27636193104066709238581684896407031114279034885792979313665270654509917850920259101427705998325347900390625 : Rat) / 3224587995889740108672537833827559754087303527664703619307977595673106251345158153356603925650201539506748156587898138983649)
def q11EdgeS003G013082F00LogP6 : Rat := ((53675223602458630085452632268564324322878806243703502580759211233193310818732790881785728001422605294303359232008457183837890625 : Rat) / 16224416232652897601417031399055947933900990580347166995550986494722707915800659400113276886845431242653266483740414011165275059059322239248248416321)
theorem q11EdgeS003G013082F00LogH6_exact : hsum (q11EdgeS003G013082F00LogY ^ 2) 6 0 = q11EdgeS003G013082F00LogH6 := by
  have hBridge1 : q11EdgeS003G013082F00LogY = N3.frac (44070484175) (2243093739727) := rfl
  have hInt2 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44070484175 : Int) * (44070484175 : Int) * (5031469525202458418034529 : Int) = (1942207575418925430625 : Int) * 2243093739727 * 2243093739727 := rfl
  have hBridge6 : (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) = N3.frac (1942207575418925430625) (5031469525202458418034529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F00LogY ^ 2) = (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) := pow_two q11EdgeS003G013082F00LogY
  have hBridge8 : (q11EdgeS003G013082F00LogY ^ 2) = N3.frac (1942207575418925430625) (5031469525202458418034529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G013082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G013082F00LogH5_exact : hsum (q11EdgeS003G013082F00LogY ^ 2) 5 1 = q11EdgeS003G013082F00LogH5 := by
  have hBridge1 : q11EdgeS003G013082F00LogY = N3.frac (44070484175) (2243093739727) := rfl
  have hInt2 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44070484175 : Int) * (44070484175 : Int) * (5031469525202458418034529 : Int) = (1942207575418925430625 : Int) * 2243093739727 * 2243093739727 := rfl
  have hBridge6 : (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) = N3.frac (1942207575418925430625) (5031469525202458418034529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F00LogY ^ 2) = (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) := pow_two q11EdgeS003G013082F00LogY
  have hBridge8 : (q11EdgeS003G013082F00LogY ^ 2) = N3.frac (1942207575418925430625) (5031469525202458418034529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1942207575418925430625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5031469525202458418034529 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G013082F00LogY ^ 2) * q11EdgeS003G013082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082F00LogY ^ 2) * q11EdgeS003G013082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082F00LogY ^ 2) * q11EdgeS003G013082F00LogH6)) = q11EdgeS003G013082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F00LogY ^ 2) 5 0 q11EdgeS003G013082F00LogH6 q11EdgeS003G013082F00LogH5 q11EdgeS003G013082F00LogH6_exact hBridge32
theorem q11EdgeS003G013082F00LogH4_exact : hsum (q11EdgeS003G013082F00LogY ^ 2) 4 2 = q11EdgeS003G013082F00LogH4 := by
  have hBridge1 : q11EdgeS003G013082F00LogY = N3.frac (44070484175) (2243093739727) := rfl
  have hInt2 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44070484175 : Int) * (44070484175 : Int) * (5031469525202458418034529 : Int) = (1942207575418925430625 : Int) * 2243093739727 * 2243093739727 := rfl
  have hBridge6 : (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) = N3.frac (1942207575418925430625) (5031469525202458418034529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F00LogY ^ 2) = (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) := pow_two q11EdgeS003G013082F00LogY
  have hBridge8 : (q11EdgeS003G013082F00LogY ^ 2) = N3.frac (1942207575418925430625) (5031469525202458418034529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F00LogH4 = N3.frac (55363644645405812927255444) (498115482995043383385418371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55346164777227042598379819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1942207575418925430625 : Int) * (1 : Int) * (55346164777227042598379819 : Int) = (1942207575418925430625 : Int) * 5031469525202458418034529 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G013082F00LogY ^ 2) * q11EdgeS003G013082F00LogH5) = N3.frac (1942207575418925430625) (55346164777227042598379819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55346164777227042598379819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (498115482995043383385418371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55346164777227042598379819 + (1942207575418925430625 : Int) * 9) * (498115482995043383385418371 : Int) = (55363644645405812927255444 : Int) * 9 * 55346164777227042598379819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082F00LogY ^ 2) * q11EdgeS003G013082F00LogH5)) = N3.frac (55363644645405812927255444) (498115482995043383385418371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (498115482995043383385418371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (498115482995043383385418371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55363644645405812927255444 : Int) * 498115482995043383385418371 = (55363644645405812927255444 : Int) * 498115482995043383385418371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082F00LogY ^ 2) * q11EdgeS003G013082F00LogH5)) = q11EdgeS003G013082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F00LogY ^ 2) 4 1 q11EdgeS003G013082F00LogH5 q11EdgeS003G013082F00LogH4 q11EdgeS003G013082F00LogH5_exact hBridge32
theorem q11EdgeS003G013082F00LogH3_exact : hsum (q11EdgeS003G013082F00LogY ^ 2) 3 3 = q11EdgeS003G013082F00LogH3 := by
  have hBridge1 : q11EdgeS003G013082F00LogY = N3.frac (44070484175) (2243093739727) := rfl
  have hInt2 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44070484175 : Int) * (44070484175 : Int) * (5031469525202458418034529 : Int) = (1942207575418925430625 : Int) * 2243093739727 * 2243093739727 := rfl
  have hBridge6 : (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) = N3.frac (1942207575418925430625) (5031469525202458418034529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F00LogY ^ 2) = (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) := pow_two q11EdgeS003G013082F00LogY
  have hBridge8 : (q11EdgeS003G013082F00LogY ^ 2) = N3.frac (1942207575418925430625) (5031469525202458418034529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F00LogH3 = N3.frac (2507005566551295942424738439685895434496451717939759) (17543770109047449275696139744708912409519985322525813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F00LogH4 = N3.frac (55363644645405812927255444) (498115482995043383385418371) := rfl
  have hInt19 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (498115482995043383385418371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2506252872721064182242305677815558915645712188932259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1942207575418925430625 : Int) * (55363644645405812927255444 : Int) * (2506252872721064182242305677815558915645712188932259 : Int) = (107527690033108597490394552905216978677075572500 : Int) * 5031469525202458418034529 * 498115482995043383385418371 := rfl
  have hBridge23 : ((q11EdgeS003G013082F00LogY ^ 2) * q11EdgeS003G013082F00LogH4) = N3.frac (107527690033108597490394552905216978677075572500) (2506252872721064182242305677815558915645712188932259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2506252872721064182242305677815558915645712188932259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17543770109047449275696139744708912409519985322525813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2506252872721064182242305677815558915645712188932259 + (107527690033108597490394552905216978677075572500 : Int) * 7) * (17543770109047449275696139744708912409519985322525813 : Int) = (2507005566551295942424738439685895434496451717939759 : Int) * 7 * 2506252872721064182242305677815558915645712188932259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082F00LogY ^ 2) * q11EdgeS003G013082F00LogH4)) = N3.frac (2507005566551295942424738439685895434496451717939759) (17543770109047449275696139744708912409519985322525813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17543770109047449275696139744708912409519985322525813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17543770109047449275696139744708912409519985322525813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2507005566551295942424738439685895434496451717939759 : Int) * 17543770109047449275696139744708912409519985322525813 = (2507005566551295942424738439685895434496451717939759 : Int) * 17543770109047449275696139744708912409519985322525813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082F00LogY ^ 2) * q11EdgeS003G013082F00LogH4)) = q11EdgeS003G013082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F00LogY ^ 2) 3 2 q11EdgeS003G013082F00LogH4 q11EdgeS003G013082F00LogH3 q11EdgeS003G013082F00LogH4_exact hBridge32
theorem q11EdgeS003G013082F00LogH2_exact : hsum (q11EdgeS003G013082F00LogY ^ 2) 2 4 = q11EdgeS003G013082F00LogH2 := by
  have hBridge1 : q11EdgeS003G013082F00LogY = N3.frac (44070484175) (2243093739727) := rfl
  have hInt2 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44070484175 : Int) * (44070484175 : Int) * (5031469525202458418034529 : Int) = (1942207575418925430625 : Int) * 2243093739727 * 2243093739727 := rfl
  have hBridge6 : (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) = N3.frac (1942207575418925430625) (5031469525202458418034529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F00LogY ^ 2) = (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) := pow_two q11EdgeS003G013082F00LogY
  have hBridge8 : (q11EdgeS003G013082F00LogY ^ 2) = N3.frac (1942207575418925430625) (5031469525202458418034529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F00LogH2 = N3.frac (88295290286844918462247607514101077089310504960772160093916170735229746393952) (441354723304150258761438265955160792309276641574564812698594682186726638985385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F00LogH3 = N3.frac (2507005566551295942424738439685895434496451717939759) (17543770109047449275696139744708912409519985322525813) := rfl
  have hInt19 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17543770109047449275696139744708912409519985322525813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88270944660830051752287653191032158461855328314912962539718936437345327797077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1942207575418925430625 : Int) * (2507005566551295942424738439685895434496451717939759 : Int) * (88270944660830051752287653191032158461855328314912962539718936437345327797077 : Int) = (4869125202973341991990864613783725491035329171839510839446859576883719375 : Int) * 5031469525202458418034529 * 17543770109047449275696139744708912409519985322525813 := rfl
  have hBridge23 : ((q11EdgeS003G013082F00LogY ^ 2) * q11EdgeS003G013082F00LogH3) = N3.frac (4869125202973341991990864613783725491035329171839510839446859576883719375) (88270944660830051752287653191032158461855328314912962539718936437345327797077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88270944660830051752287653191032158461855328314912962539718936437345327797077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (441354723304150258761438265955160792309276641574564812698594682186726638985385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88270944660830051752287653191032158461855328314912962539718936437345327797077 + (4869125202973341991990864613783725491035329171839510839446859576883719375 : Int) * 5) * (441354723304150258761438265955160792309276641574564812698594682186726638985385 : Int) = (88295290286844918462247607514101077089310504960772160093916170735229746393952 : Int) * 5 * 88270944660830051752287653191032158461855328314912962539718936437345327797077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082F00LogY ^ 2) * q11EdgeS003G013082F00LogH3)) = N3.frac (88295290286844918462247607514101077089310504960772160093916170735229746393952) (441354723304150258761438265955160792309276641574564812698594682186726638985385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (441354723304150258761438265955160792309276641574564812698594682186726638985385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (441354723304150258761438265955160792309276641574564812698594682186726638985385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88295290286844918462247607514101077089310504960772160093916170735229746393952 : Int) * 441354723304150258761438265955160792309276641574564812698594682186726638985385 = (88295290286844918462247607514101077089310504960772160093916170735229746393952 : Int) * 441354723304150258761438265955160792309276641574564812698594682186726638985385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082F00LogY ^ 2) * q11EdgeS003G013082F00LogH3)) = q11EdgeS003G013082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F00LogY ^ 2) 2 3 q11EdgeS003G013082F00LogH3 q11EdgeS003G013082F00LogH2 q11EdgeS003G013082F00LogH3_exact hBridge32
theorem q11EdgeS003G013082F00LogH1_exact : hsum (q11EdgeS003G013082F00LogY ^ 2) 1 5 = q11EdgeS003G013082F00LogH1 := by
  have hBridge1 : q11EdgeS003G013082F00LogY = N3.frac (44070484175) (2243093739727) := rfl
  have hInt2 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44070484175 : Int) * (44070484175 : Int) * (5031469525202458418034529 : Int) = (1942207575418925430625 : Int) * 2243093739727 * 2243093739727 := rfl
  have hBridge6 : (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) = N3.frac (1942207575418925430625) (5031469525202458418034529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F00LogY ^ 2) = (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) := pow_two q11EdgeS003G013082F00LogY
  have hBridge8 : (q11EdgeS003G013082F00LogY ^ 2) = N3.frac (1942207575418925430625) (5031469525202458418034529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F00LogH1 = N3.frac (148078486896933472123283069560838246024184255165981549352111614736418521171485832570643136265729539911) (444132568021799062410253282357267395598739722341699866561099717584785476431409755920157731267691271733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F00LogH2 = N3.frac (88295290286844918462247607514101077089310504960772160093916170735229746393952) (441354723304150258761438265955160792309276641574564812698594682186726638985385) := rfl
  have hInt19 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (441354723304150258761438265955160792309276641574564812698594682186726638985385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (444132568021799062410253282357267395598739722341699866561099717584785476431409755920157731267691271733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1942207575418925430625 : Int) * (88295290286844918462247607514101077089310504960772160093916170735229746393952 : Int) * (444132568021799062410253282357267395598739722341699866561099717584785476431409755920157731267691271733 : Int) = (34297556333784653198642108415780824604347718748260498411708874823362361015913930590559176499116000 : Int) * 5031469525202458418034529 * 441354723304150258761438265955160792309276641574564812698594682186726638985385 := rfl
  have hBridge23 : ((q11EdgeS003G013082F00LogY ^ 2) * q11EdgeS003G013082F00LogH2) = N3.frac (34297556333784653198642108415780824604347718748260498411708874823362361015913930590559176499116000) (444132568021799062410253282357267395598739722341699866561099717584785476431409755920157731267691271733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (444132568021799062410253282357267395598739722341699866561099717584785476431409755920157731267691271733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (444132568021799062410253282357267395598739722341699866561099717584785476431409755920157731267691271733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 444132568021799062410253282357267395598739722341699866561099717584785476431409755920157731267691271733 + (34297556333784653198642108415780824604347718748260498411708874823362361015913930590559176499116000 : Int) * 3) * (444132568021799062410253282357267395598739722341699866561099717584785476431409755920157731267691271733 : Int) = (148078486896933472123283069560838246024184255165981549352111614736418521171485832570643136265729539911 : Int) * 3 * 444132568021799062410253282357267395598739722341699866561099717584785476431409755920157731267691271733 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082F00LogY ^ 2) * q11EdgeS003G013082F00LogH2)) = N3.frac (148078486896933472123283069560838246024184255165981549352111614736418521171485832570643136265729539911) (444132568021799062410253282357267395598739722341699866561099717584785476431409755920157731267691271733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (444132568021799062410253282357267395598739722341699866561099717584785476431409755920157731267691271733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (444132568021799062410253282357267395598739722341699866561099717584785476431409755920157731267691271733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (148078486896933472123283069560838246024184255165981549352111614736418521171485832570643136265729539911 : Int) * 444132568021799062410253282357267395598739722341699866561099717584785476431409755920157731267691271733 = (148078486896933472123283069560838246024184255165981549352111614736418521171485832570643136265729539911 : Int) * 444132568021799062410253282357267395598739722341699866561099717584785476431409755920157731267691271733 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082F00LogY ^ 2) * q11EdgeS003G013082F00LogH2)) = q11EdgeS003G013082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F00LogY ^ 2) 1 4 q11EdgeS003G013082F00LogH2 q11EdgeS003G013082F00LogH1 q11EdgeS003G013082F00LogH2_exact hBridge32
theorem q11EdgeS003G013082F00LogH0_exact : hsum (q11EdgeS003G013082F00LogY ^ 2) 0 6 = q11EdgeS003G013082F00LogH0 := by
  have hBridge1 : q11EdgeS003G013082F00LogY = N3.frac (44070484175) (2243093739727) := rfl
  have hInt2 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44070484175 : Int) * (44070484175 : Int) * (5031469525202458418034529 : Int) = (1942207575418925430625 : Int) * 2243093739727 * 2243093739727 := rfl
  have hBridge6 : (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) = N3.frac (1942207575418925430625) (5031469525202458418034529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F00LogY ^ 2) = (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) := pow_two q11EdgeS003G013082F00LogY
  have hBridge8 : (q11EdgeS003G013082F00LogY ^ 2) = N3.frac (1942207575418925430625) (5031469525202458418034529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F00LogH0 = N3.frac (2234927080310597691587787206828870444340283774957070361511150135023262323910340676159002395679347467330086202843175409114843132) (2234639481151589895310068718842498909582501344671639608180428473801462632182194600276126520475589666878176472515413410315668757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F00LogH1 = N3.frac (148078486896933472123283069560838246024184255165981549352111614736418521171485832570643136265729539911) (444132568021799062410253282357267395598739722341699866561099717584785476431409755920157731267691271733) := rfl
  have hInt19 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (444132568021799062410253282357267395598739722341699866561099717584785476431409755920157731267691271733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2234639481151589895310068718842498909582501344671639608180428473801462632182194600276126520475589666878176472515413410315668757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1942207575418925430625 : Int) * (148078486896933472123283069560838246024184255165981549352111614736418521171485832570643136265729539911 : Int) * (2234639481151589895310068718842498909582501344671639608180428473801462632182194600276126520475589666878176472515413410315668757 : Int) = (287599159007796277718487986371534757782430285430753330721661221799691728146075882875875203757800451909730327761998799174375 : Int) * 5031469525202458418034529 * 444132568021799062410253282357267395598739722341699866561099717584785476431409755920157731267691271733 := rfl
  have hBridge23 : ((q11EdgeS003G013082F00LogY ^ 2) * q11EdgeS003G013082F00LogH1) = N3.frac (287599159007796277718487986371534757782430285430753330721661221799691728146075882875875203757800451909730327761998799174375) (2234639481151589895310068718842498909582501344671639608180428473801462632182194600276126520475589666878176472515413410315668757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2234639481151589895310068718842498909582501344671639608180428473801462632182194600276126520475589666878176472515413410315668757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2234639481151589895310068718842498909582501344671639608180428473801462632182194600276126520475589666878176472515413410315668757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2234639481151589895310068718842498909582501344671639608180428473801462632182194600276126520475589666878176472515413410315668757 + (287599159007796277718487986371534757782430285430753330721661221799691728146075882875875203757800451909730327761998799174375 : Int) * 1) * (2234639481151589895310068718842498909582501344671639608180428473801462632182194600276126520475589666878176472515413410315668757 : Int) = (2234927080310597691587787206828870444340283774957070361511150135023262323910340676159002395679347467330086202843175409114843132 : Int) * 1 * 2234639481151589895310068718842498909582501344671639608180428473801462632182194600276126520475589666878176472515413410315668757 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082F00LogY ^ 2) * q11EdgeS003G013082F00LogH1)) = N3.frac (2234927080310597691587787206828870444340283774957070361511150135023262323910340676159002395679347467330086202843175409114843132) (2234639481151589895310068718842498909582501344671639608180428473801462632182194600276126520475589666878176472515413410315668757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2234639481151589895310068718842498909582501344671639608180428473801462632182194600276126520475589666878176472515413410315668757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2234639481151589895310068718842498909582501344671639608180428473801462632182194600276126520475589666878176472515413410315668757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2234927080310597691587787206828870444340283774957070361511150135023262323910340676159002395679347467330086202843175409114843132 : Int) * 2234639481151589895310068718842498909582501344671639608180428473801462632182194600276126520475589666878176472515413410315668757 = (2234927080310597691587787206828870444340283774957070361511150135023262323910340676159002395679347467330086202843175409114843132 : Int) * 2234639481151589895310068718842498909582501344671639608180428473801462632182194600276126520475589666878176472515413410315668757 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082F00LogY ^ 2) * q11EdgeS003G013082F00LogH1)) = q11EdgeS003G013082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F00LogY ^ 2) 0 5 q11EdgeS003G013082F00LogH1 q11EdgeS003G013082F00LogH0 q11EdgeS003G013082F00LogH1_exact hBridge32
theorem q11EdgeS003G013082F00LogP0_exact : (q11EdgeS003G013082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G013082F00LogP0 := by
  have hBridge1 : q11EdgeS003G013082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G013082F00LogP1_exact : (q11EdgeS003G013082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G013082F00LogP1 := by
  have hBridge1 : q11EdgeS003G013082F00LogP1 = N3.frac (1942207575418925430625) (5031469525202458418034529) := rfl
  have hBridge2 : q11EdgeS003G013082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082F00LogY = N3.frac (44070484175) (2243093739727) := rfl
  have hInt4 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44070484175 : Int) * (44070484175 : Int) * (5031469525202458418034529 : Int) = (1942207575418925430625 : Int) * 2243093739727 * 2243093739727 := rfl
  have hBridge8 : (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) = N3.frac (1942207575418925430625) (5031469525202458418034529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F00LogY ^ 2) = (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) := pow_two q11EdgeS003G013082F00LogY
  have hBridge10 : (q11EdgeS003G013082F00LogY ^ 2) = N3.frac (1942207575418925430625) (5031469525202458418034529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1942207575418925430625 : Int) * (5031469525202458418034529 : Int) = (1942207575418925430625 : Int) * 1 * 5031469525202458418034529 := rfl
  have hBridge15 : (q11EdgeS003G013082F00LogP0 * (q11EdgeS003G013082F00LogY ^ 2)) = N3.frac (1942207575418925430625) (5031469525202458418034529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1942207575418925430625 : Int) * 5031469525202458418034529 = (1942207575418925430625 : Int) * 5031469525202458418034529 := rfl
  have hBridge19 : (q11EdgeS003G013082F00LogP0 * (q11EdgeS003G013082F00LogY ^ 2)) = q11EdgeS003G013082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F00LogY ^ 2) 0 q11EdgeS003G013082F00LogP0 q11EdgeS003G013082F00LogP1 q11EdgeS003G013082F00LogP0_exact hBridge19
theorem q11EdgeS003G013082F00LogP2_exact : (q11EdgeS003G013082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G013082F00LogP2 := by
  have hBridge1 : q11EdgeS003G013082F00LogP2 = N3.frac (3772170266014660914615522485174341687890625) (25315685583041052345881875533490494097431436251841) := rfl
  have hBridge2 : q11EdgeS003G013082F00LogP1 = N3.frac (1942207575418925430625) (5031469525202458418034529) := rfl
  have hBridge3 : q11EdgeS003G013082F00LogY = N3.frac (44070484175) (2243093739727) := rfl
  have hInt4 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44070484175 : Int) * (44070484175 : Int) * (5031469525202458418034529 : Int) = (1942207575418925430625 : Int) * 2243093739727 * 2243093739727 := rfl
  have hBridge8 : (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) = N3.frac (1942207575418925430625) (5031469525202458418034529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F00LogY ^ 2) = (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) := pow_two q11EdgeS003G013082F00LogY
  have hBridge10 : (q11EdgeS003G013082F00LogY ^ 2) = N3.frac (1942207575418925430625) (5031469525202458418034529) := hBridge9.trans hBridge8
  have hInt11 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25315685583041052345881875533490494097431436251841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1942207575418925430625 : Int) * (1942207575418925430625 : Int) * (25315685583041052345881875533490494097431436251841 : Int) = (3772170266014660914615522485174341687890625 : Int) * 5031469525202458418034529 * 5031469525202458418034529 := rfl
  have hBridge15 : (q11EdgeS003G013082F00LogP1 * (q11EdgeS003G013082F00LogY ^ 2)) = N3.frac (3772170266014660914615522485174341687890625) (25315685583041052345881875533490494097431436251841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25315685583041052345881875533490494097431436251841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25315685583041052345881875533490494097431436251841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3772170266014660914615522485174341687890625 : Int) * 25315685583041052345881875533490494097431436251841 = (3772170266014660914615522485174341687890625 : Int) * 25315685583041052345881875533490494097431436251841 := rfl
  have hBridge19 : (q11EdgeS003G013082F00LogP1 * (q11EdgeS003G013082F00LogY ^ 2)) = q11EdgeS003G013082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F00LogY ^ 2) 1 q11EdgeS003G013082F00LogP1 q11EdgeS003G013082F00LogP2 q11EdgeS003G013082F00LogP1_exact hBridge19
theorem q11EdgeS003G013082F00LogP3_exact : (q11EdgeS003G013082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G013082F00LogP3 := by
  have hBridge1 : q11EdgeS003G013082F00LogP3 = N3.frac (7326337666423697542503708609507095735270488916284844426025390625) (127375100520678285356836440391099795760252999011418416363230788509877817889) := rfl
  have hBridge2 : q11EdgeS003G013082F00LogP2 = N3.frac (3772170266014660914615522485174341687890625) (25315685583041052345881875533490494097431436251841) := rfl
  have hBridge3 : q11EdgeS003G013082F00LogY = N3.frac (44070484175) (2243093739727) := rfl
  have hInt4 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44070484175 : Int) * (44070484175 : Int) * (5031469525202458418034529 : Int) = (1942207575418925430625 : Int) * 2243093739727 * 2243093739727 := rfl
  have hBridge8 : (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) = N3.frac (1942207575418925430625) (5031469525202458418034529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F00LogY ^ 2) = (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) := pow_two q11EdgeS003G013082F00LogY
  have hBridge10 : (q11EdgeS003G013082F00LogY ^ 2) = N3.frac (1942207575418925430625) (5031469525202458418034529) := hBridge9.trans hBridge8
  have hInt11 : (25315685583041052345881875533490494097431436251841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127375100520678285356836440391099795760252999011418416363230788509877817889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3772170266014660914615522485174341687890625 : Int) * (1942207575418925430625 : Int) * (127375100520678285356836440391099795760252999011418416363230788509877817889 : Int) = (7326337666423697542503708609507095735270488916284844426025390625 : Int) * 25315685583041052345881875533490494097431436251841 * 5031469525202458418034529 := rfl
  have hBridge15 : (q11EdgeS003G013082F00LogP2 * (q11EdgeS003G013082F00LogY ^ 2)) = N3.frac (7326337666423697542503708609507095735270488916284844426025390625) (127375100520678285356836440391099795760252999011418416363230788509877817889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127375100520678285356836440391099795760252999011418416363230788509877817889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127375100520678285356836440391099795760252999011418416363230788509877817889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7326337666423697542503708609507095735270488916284844426025390625 : Int) * 127375100520678285356836440391099795760252999011418416363230788509877817889 = (7326337666423697542503708609507095735270488916284844426025390625 : Int) * 127375100520678285356836440391099795760252999011418416363230788509877817889 := rfl
  have hBridge19 : (q11EdgeS003G013082F00LogP2 * (q11EdgeS003G013082F00LogY ^ 2)) = q11EdgeS003G013082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F00LogY ^ 2) 2 q11EdgeS003G013082F00LogP2 q11EdgeS003G013082F00LogP3 q11EdgeS003G013082F00LogP2_exact hBridge19
theorem q11EdgeS003G013082F00LogP4_exact : (q11EdgeS003G013082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G013082F00LogP4 := by
  have hBridge1 : q11EdgeS003G013082F00LogP4 = N3.frac (14229268515805117688370292423675518723189818297053256272031958840542802099761962890625) (640883936539392586450581937023473875322856742195815103262770155245000687491211769004556610775889281) := rfl
  have hBridge2 : q11EdgeS003G013082F00LogP3 = N3.frac (7326337666423697542503708609507095735270488916284844426025390625) (127375100520678285356836440391099795760252999011418416363230788509877817889) := rfl
  have hBridge3 : q11EdgeS003G013082F00LogY = N3.frac (44070484175) (2243093739727) := rfl
  have hInt4 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44070484175 : Int) * (44070484175 : Int) * (5031469525202458418034529 : Int) = (1942207575418925430625 : Int) * 2243093739727 * 2243093739727 := rfl
  have hBridge8 : (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) = N3.frac (1942207575418925430625) (5031469525202458418034529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F00LogY ^ 2) = (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) := pow_two q11EdgeS003G013082F00LogY
  have hBridge10 : (q11EdgeS003G013082F00LogY ^ 2) = N3.frac (1942207575418925430625) (5031469525202458418034529) := hBridge9.trans hBridge8
  have hInt11 : (127375100520678285356836440391099795760252999011418416363230788509877817889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (640883936539392586450581937023473875322856742195815103262770155245000687491211769004556610775889281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7326337666423697542503708609507095735270488916284844426025390625 : Int) * (1942207575418925430625 : Int) * (640883936539392586450581937023473875322856742195815103262770155245000687491211769004556610775889281 : Int) = (14229268515805117688370292423675518723189818297053256272031958840542802099761962890625 : Int) * 127375100520678285356836440391099795760252999011418416363230788509877817889 * 5031469525202458418034529 := rfl
  have hBridge15 : (q11EdgeS003G013082F00LogP3 * (q11EdgeS003G013082F00LogY ^ 2)) = N3.frac (14229268515805117688370292423675518723189818297053256272031958840542802099761962890625) (640883936539392586450581937023473875322856742195815103262770155245000687491211769004556610775889281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (640883936539392586450581937023473875322856742195815103262770155245000687491211769004556610775889281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (640883936539392586450581937023473875322856742195815103262770155245000687491211769004556610775889281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14229268515805117688370292423675518723189818297053256272031958840542802099761962890625 : Int) * 640883936539392586450581937023473875322856742195815103262770155245000687491211769004556610775889281 = (14229268515805117688370292423675518723189818297053256272031958840542802099761962890625 : Int) * 640883936539392586450581937023473875322856742195815103262770155245000687491211769004556610775889281 := rfl
  have hBridge19 : (q11EdgeS003G013082F00LogP3 * (q11EdgeS003G013082F00LogY ^ 2)) = q11EdgeS003G013082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F00LogY ^ 2) 3 q11EdgeS003G013082F00LogP3 q11EdgeS003G013082F00LogP4 q11EdgeS003G013082F00LogP3_exact hBridge19
theorem q11EdgeS003G013082F00LogP5_exact : (q11EdgeS003G013082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G013082F00LogP5 := by
  have hBridge1 : q11EdgeS003G013082F00LogP5 = N3.frac (27636193104066709238581684896407031114279034885792979313665270654509917850920259101427705998325347900390625) (3224587995889740108672537833827559754087303527664703619307977595673106251345158153356603925650201539506748156587898138983649) := rfl
  have hBridge2 : q11EdgeS003G013082F00LogP4 = N3.frac (14229268515805117688370292423675518723189818297053256272031958840542802099761962890625) (640883936539392586450581937023473875322856742195815103262770155245000687491211769004556610775889281) := rfl
  have hBridge3 : q11EdgeS003G013082F00LogY = N3.frac (44070484175) (2243093739727) := rfl
  have hInt4 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44070484175 : Int) * (44070484175 : Int) * (5031469525202458418034529 : Int) = (1942207575418925430625 : Int) * 2243093739727 * 2243093739727 := rfl
  have hBridge8 : (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) = N3.frac (1942207575418925430625) (5031469525202458418034529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F00LogY ^ 2) = (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) := pow_two q11EdgeS003G013082F00LogY
  have hBridge10 : (q11EdgeS003G013082F00LogY ^ 2) = N3.frac (1942207575418925430625) (5031469525202458418034529) := hBridge9.trans hBridge8
  have hInt11 : (640883936539392586450581937023473875322856742195815103262770155245000687491211769004556610775889281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3224587995889740108672537833827559754087303527664703619307977595673106251345158153356603925650201539506748156587898138983649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14229268515805117688370292423675518723189818297053256272031958840542802099761962890625 : Int) * (1942207575418925430625 : Int) * (3224587995889740108672537833827559754087303527664703619307977595673106251345158153356603925650201539506748156587898138983649 : Int) = (27636193104066709238581684896407031114279034885792979313665270654509917850920259101427705998325347900390625 : Int) * 640883936539392586450581937023473875322856742195815103262770155245000687491211769004556610775889281 * 5031469525202458418034529 := rfl
  have hBridge15 : (q11EdgeS003G013082F00LogP4 * (q11EdgeS003G013082F00LogY ^ 2)) = N3.frac (27636193104066709238581684896407031114279034885792979313665270654509917850920259101427705998325347900390625) (3224587995889740108672537833827559754087303527664703619307977595673106251345158153356603925650201539506748156587898138983649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3224587995889740108672537833827559754087303527664703619307977595673106251345158153356603925650201539506748156587898138983649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3224587995889740108672537833827559754087303527664703619307977595673106251345158153356603925650201539506748156587898138983649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27636193104066709238581684896407031114279034885792979313665270654509917850920259101427705998325347900390625 : Int) * 3224587995889740108672537833827559754087303527664703619307977595673106251345158153356603925650201539506748156587898138983649 = (27636193104066709238581684896407031114279034885792979313665270654509917850920259101427705998325347900390625 : Int) * 3224587995889740108672537833827559754087303527664703619307977595673106251345158153356603925650201539506748156587898138983649 := rfl
  have hBridge19 : (q11EdgeS003G013082F00LogP4 * (q11EdgeS003G013082F00LogY ^ 2)) = q11EdgeS003G013082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F00LogY ^ 2) 4 q11EdgeS003G013082F00LogP4 q11EdgeS003G013082F00LogP5 q11EdgeS003G013082F00LogP4_exact hBridge19
theorem q11EdgeS003G013082F00LogP6_exact : (q11EdgeS003G013082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G013082F00LogP6 := by
  have hBridge1 : q11EdgeS003G013082F00LogP6 = N3.frac (53675223602458630085452632268564324322878806243703502580759211233193310818732790881785728001422605294303359232008457183837890625) (16224416232652897601417031399055947933900990580347166995550986494722707915800659400113276886845431242653266483740414011165275059059322239248248416321) := rfl
  have hBridge2 : q11EdgeS003G013082F00LogP5 = N3.frac (27636193104066709238581684896407031114279034885792979313665270654509917850920259101427705998325347900390625) (3224587995889740108672537833827559754087303527664703619307977595673106251345158153356603925650201539506748156587898138983649) := rfl
  have hBridge3 : q11EdgeS003G013082F00LogY = N3.frac (44070484175) (2243093739727) := rfl
  have hInt4 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44070484175 : Int) * (44070484175 : Int) * (5031469525202458418034529 : Int) = (1942207575418925430625 : Int) * 2243093739727 * 2243093739727 := rfl
  have hBridge8 : (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) = N3.frac (1942207575418925430625) (5031469525202458418034529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F00LogY ^ 2) = (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) := pow_two q11EdgeS003G013082F00LogY
  have hBridge10 : (q11EdgeS003G013082F00LogY ^ 2) = N3.frac (1942207575418925430625) (5031469525202458418034529) := hBridge9.trans hBridge8
  have hInt11 : (3224587995889740108672537833827559754087303527664703619307977595673106251345158153356603925650201539506748156587898138983649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16224416232652897601417031399055947933900990580347166995550986494722707915800659400113276886845431242653266483740414011165275059059322239248248416321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27636193104066709238581684896407031114279034885792979313665270654509917850920259101427705998325347900390625 : Int) * (1942207575418925430625 : Int) * (16224416232652897601417031399055947933900990580347166995550986494722707915800659400113276886845431242653266483740414011165275059059322239248248416321 : Int) = (53675223602458630085452632268564324322878806243703502580759211233193310818732790881785728001422605294303359232008457183837890625 : Int) * 3224587995889740108672537833827559754087303527664703619307977595673106251345158153356603925650201539506748156587898138983649 * 5031469525202458418034529 := rfl
  have hBridge15 : (q11EdgeS003G013082F00LogP5 * (q11EdgeS003G013082F00LogY ^ 2)) = N3.frac (53675223602458630085452632268564324322878806243703502580759211233193310818732790881785728001422605294303359232008457183837890625) (16224416232652897601417031399055947933900990580347166995550986494722707915800659400113276886845431242653266483740414011165275059059322239248248416321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16224416232652897601417031399055947933900990580347166995550986494722707915800659400113276886845431242653266483740414011165275059059322239248248416321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16224416232652897601417031399055947933900990580347166995550986494722707915800659400113276886845431242653266483740414011165275059059322239248248416321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53675223602458630085452632268564324322878806243703502580759211233193310818732790881785728001422605294303359232008457183837890625 : Int) * 16224416232652897601417031399055947933900990580347166995550986494722707915800659400113276886845431242653266483740414011165275059059322239248248416321 = (53675223602458630085452632268564324322878806243703502580759211233193310818732790881785728001422605294303359232008457183837890625 : Int) * 16224416232652897601417031399055947933900990580347166995550986494722707915800659400113276886845431242653266483740414011165275059059322239248248416321 := rfl
  have hBridge19 : (q11EdgeS003G013082F00LogP5 * (q11EdgeS003G013082F00LogY ^ 2)) = q11EdgeS003G013082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F00LogY ^ 2) 5 q11EdgeS003G013082F00LogP5 q11EdgeS003G013082F00LogP6 q11EdgeS003G013082F00LogP5_exact hBridge19
def q11EdgeS003G013082F00LogPositive : QI := ⟨((145598771119 : Rat) / 68719476736), ((1164790168953 : Rat) / 549755813888)⟩
theorem q11EdgeS003G013082F00LogPositive_exact : logPos q11EdgeS003G013082F00LogArgument q11EdgeS003G013082F00LogK = q11EdgeS003G013082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G013082F00LogArgument q11EdgeS003G013082F00LogK q11EdgeS003G013082F00LogDown q11EdgeS003G013082F00LogUp q11EdgeS003G013082F00LogY q11EdgeS003G013082F00LogH0 q11EdgeS003G013082F00LogP6 q11EdgeS003G013082F00LogPositive
    q11EdgeS003G013082F00LogDown_exact q11EdgeS003G013082F00LogUp_exact q11EdgeS003G013082F00LogY_exact q11EdgeS003G013082F00LogH0_exact q11EdgeS003G013082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F00LogDown = N3.frac (1143582111951) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G013082F00LogUp = N3.frac (71473881997) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G013082F00LogY = N3.frac (44070484175) (2243093739727) := rfl
  have hBridge7 : q11EdgeS003G013082F00LogH0 = N3.frac (2234927080310597691587787206828870444340283774957070361511150135023262323910340676159002395679347467330086202843175409114843132) (2234639481151589895310068718842498909582501344671639608180428473801462632182194600276126520475589666878176472515413410315668757) := rfl
  have hBridge8 : q11EdgeS003G013082F00LogP6 = N3.frac (53675223602458630085452632268564324322878806243703502580759211233193310818732790881785728001422605294303359232008457183837890625) (16224416232652897601417031399055947933900990580347166995550986494722707915800659400113276886845431242653266483740414011165275059059322239248248416321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1143582111951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1143582111950 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G013082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2243093739727 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2243093739726 rfl
  have hInt15 : (0 : Int) * 2243093739727 ≤ (44070484175 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44070484175 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G013082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2234639481151589895310068718842498909582501344671639608180428473801462632182194600276126520475589666878176472515413410315668757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5012505830717922706862886460785780589797332577458514293550214287068557859744003948755442543651394464493287009056863697194420151724103609339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44070484175 : Int) * (2234927080310597691587787206828870444340283774957070361511150135023262323910340676159002395679347467330086202843175409114843132 : Int) * (5012505830717922706862886460785780589797332577458514293550214287068557859744003948755442543651394464493287009056863697194420151724103609339 : Int) = (98494318525107149651911106721819186850423694419254830671338671111591795502764392887524114862573770933296893503786001874144845006413436100 : Int) * 2243093739727 * 2234639481151589895310068718842498909582501344671639608180428473801462632182194600276126520475589666878176472515413410315668757 := rfl
  have hBridge21 : (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogH0) = N3.frac (98494318525107149651911106721819186850423694419254830671338671111591795502764392887524114862573770933296893503786001874144845006413436100) (5012505830717922706862886460785780589797332577458514293550214287068557859744003948755442543651394464493287009056863697194420151724103609339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5012505830717922706862886460785780589797332577458514293550214287068557859744003948755442543651394464493287009056863697194420151724103609339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5012505830717922706862886460785780589797332577458514293550214287068557859744003948755442543651394464493287009056863697194420151724103609339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (98494318525107149651911106721819186850423694419254830671338671111591795502764392887524114862573770933296893503786001874144845006413436100 : Int) * (5012505830717922706862886460785780589797332577458514293550214287068557859744003948755442543651394464493287009056863697194420151724103609339 : Int) = (196988637050214299303822213443638373700847388838509661342677342223183591005528785775048229725147541866593787007572003748289690012826872200 : Int) * 1 * 5012505830717922706862886460785780589797332577458514293550214287068557859744003948755442543651394464493287009056863697194420151724103609339 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogH0)) = N3.frac (196988637050214299303822213443638373700847388838509661342677342223183591005528785775048229725147541866593787007572003748289690012826872200) (5012505830717922706862886460785780589797332577458514293550214287068557859744003948755442543651394464493287009056863697194420151724103609339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16224416232652897601417031399055947933900990580347166995550986494722707915800659400113276886845431242653266483740414011165275059059322239248248416321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (36392886482188832571085317215418989148356971964620726886020249067351629848721606927252666659538750577887160310985592703391985565305975912377333357299777112884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44070484175 : Int) * (53675223602458630085452632268564324322878806243703502580759211233193310818732790881785728001422605294303359232008457183837890625 : Int) * (36392886482188832571085317215418989148356971964620726886020249067351629848721606927252666659538750577887160310985592703391985565305975912377333357299777112884367 : Int) = (2365493092361739548273119128103858405040998021006026403877420478137928039152819754109322221627549304109867410683568865786492824554443359375 : Int) * 2243093739727 * 16224416232652897601417031399055947933900990580347166995550986494722707915800659400113276886845431242653266483740414011165275059059322239248248416321 := rfl
  have hBridge31 : (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogP6) = N3.frac (2365493092361739548273119128103858405040998021006026403877420478137928039152819754109322221627549304109867410683568865786492824554443359375) (36392886482188832571085317215418989148356971964620726886020249067351629848721606927252666659538750577887160310985592703391985565305975912377333357299777112884367) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2243093739727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (44070484175 : Int) * (44070484175 : Int) * (5031469525202458418034529 : Int) = (1942207575418925430625 : Int) * 2243093739727 * 2243093739727 := rfl
  have hBridge36 : (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) = N3.frac (1942207575418925430625) (5031469525202458418034529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G013082F00LogY ^ 2) = (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogY) := pow_two q11EdgeS003G013082F00LogY
  have hBridge38 : (q11EdgeS003G013082F00LogY ^ 2) = N3.frac (1942207575418925430625) (5031469525202458418034529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5031469525202458418034529 - (1942207575418925430625 : Int) * 1) * (5031469525202458418034529 : Int) = (5029527317627039492603904 : Int) * 1 * 5031469525202458418034529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G013082F00LogY ^ 2)) = N3.frac (5029527317627039492603904) (5031469525202458418034529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (36392886482188832571085317215418989148356971964620726886020249067351629848721606927252666659538750577887160310985592703391985565305975912377333357299777112884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5031469525202458418034529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (36378838391573750488353459449627674453021896189214966691589271940223612505576164192764364036829874559577400518270500458354288055975715731415498949675448891604992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5029527317627039492603904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2365493092361739548273119128103858405040998021006026403877420478137928039152819754109322221627549304109867410683568865786492824554443359375 : Int) * 5031469525202458418034529 * (36378838391573750488353459449627674453021896189214966691589271940223612505576164192764364036829874559577400518270500458354288055975715731415498949675448891604992 : Int) = (2365493092361739548273119128103858405040998021006026403877420478137928039152819754109322221627549304109867410683568865786492824554443359375 : Int) * 36392886482188832571085317215418989148356971964620726886020249067351629848721606927252666659538750577887160310985592703391985565305975912377333357299777112884367 * (5029527317627039492603904 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogP6) / ((1 : Rat) - (q11EdgeS003G013082F00LogY ^ 2))) = N3.frac (2365493092361739548273119128103858405040998021006026403877420478137928039152819754109322221627549304109867410683568865786492824554443359375) (36378838391573750488353459449627674453021896189214966691589271940223612505576164192764364036829874559577400518270500458354288055975715731415498949675448891604992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36378838391573750488353459449627674453021896189214966691589271940223612505576164192764364036829874559577400518270500458354288055975715731415498949675448891604992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18189419195786875244176729724813837226510948094607483345794635970111806252788082096382182018414937279788700259135250229177144027987857865707749474837724445802496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2365493092361739548273119128103858405040998021006026403877420478137928039152819754109322221627549304109867410683568865786492824554443359375 : Int) * (18189419195786875244176729724813837226510948094607483345794635970111806252788082096382182018414937279788700259135250229177144027987857865707749474837724445802496 : Int) = (2365493092361739548273119128103858405040998021006026403877420478137928039152819754109322221627549304109867410683568865786492824554443359375 : Int) * 1 * 36378838391573750488353459449627674453021896189214966691589271940223612505576164192764364036829874559577400518270500458354288055975715731415498949675448891604992 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogP6) / ((1 : Rat) - (q11EdgeS003G013082F00LogY ^ 2)))) = N3.frac (2365493092361739548273119128103858405040998021006026403877420478137928039152819754109322221627549304109867410683568865786492824554443359375) (18189419195786875244176729724813837226510948094607483345794635970111806252788082096382182018414937279788700259135250229177144027987857865707749474837724445802496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G013082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G013082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G013082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G013082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((71473881997 : Int) * 1099511627776 - (1143582111951 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G013082F00LogUp - q11EdgeS003G013082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1143582111951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1143582111951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1143582111951 : Int) = (1 : Int) * 1099511627776 * (1143582111951 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G013082F00LogUp - q11EdgeS003G013082F00LogDown) / q11EdgeS003G013082F00LogDown) = N3.frac (1) (1143582111951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5012505830717922706862886460785780589797332577458514293550214287068557859744003948755442543651394464493287009056863697194420151724103609339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (18189419195786875244176729724813837226510948094607483345794635970111806252788082096382182018414937279788700259135250229177144027987857865707749474837724445802496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4201755834226768181404824566431996399324029009854328652878560909095827244394046964264284046253850511631189759860242802939920270465195166978490128687514346980376576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((196988637050214299303822213443638373700847388838509661342677342223183591005528785775048229725147541866593787007572003748289690012826872200 : Int) * 18189419195786875244176729724813837226510948094607483345794635970111806252788082096382182018414937279788700259135250229177144027987857865707749474837724445802496 - (2365493092361739548273119128103858405040998021006026403877420478137928039152819754109322221627549304109867410683568865786492824554443359375 : Int) * 5012505830717922706862886460785780589797332577458514293550214287068557859744003948755442543651394464493287009056863697194420151724103609339) * (4201755834226768181404824566431996399324029009854328652878560909095827244394046964264284046253850511631189759860242802939920270465195166978490128687514346980376576 : Int) = (165126621884361795679001718365991286661124968594067631773381646160980134363951971417923153749870179930214940216483416076656785908422972353279230121818443888829175 : Int) * 5012505830717922706862886460785780589797332577458514293550214287068557859744003948755442543651394464493287009056863697194420151724103609339 * 18189419195786875244176729724813837226510948094607483345794635970111806252788082096382182018414937279788700259135250229177144027987857865707749474837724445802496 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogP6) / ((1 : Rat) - (q11EdgeS003G013082F00LogY ^ 2))))) = N3.frac (165126621884361795679001718365991286661124968594067631773381646160980134363951971417923153749870179930214940216483416076656785908422972353279230121818443888829175) (4201755834226768181404824566431996399324029009854328652878560909095827244394046964264284046253850511631189759860242802939920270465195166978490128687514346980376576) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G013082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4201755834226768181404824566431996399324029009854328652878560909095827244394046964264284046253850511631189759860242802939920270465195166978490128687514346980376576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2003553311456092920973217280593870353376402382781185461463242010639108297535918695575849555136609321418375854425546075315437445862386306275601448386914418688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((165126621884361795679001718365991286661124968594067631773381646160980134363951971417923153749870179930214940216483416076656785908422972353279230121818443888829175 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 4201755834226768181404824566431996399324029009854328652878560909095827244394046964264284046253850511631189759860242802939920270465195166978490128687514346980376576) * (2003553311456092920973217280593870353376402382781185461463242010639108297535918695575849555136609321418375854425546075315437445862386306275601448386914418688000000000000000000000 : Int) = (4245010495935019371087468854455537232069034623325251542129135310580106198753689167889299514829058902211728706303342732150229391817382796333513256599317724523558091807855617726563 : Int) * 4201755834226768181404824566431996399324029009854328652878560909095827244394046964264284046253850511631189759860242802939920270465195166978490128687514346980376576 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogP6) / ((1 : Rat) - (q11EdgeS003G013082F00LogY ^ 2))))) + ((q11EdgeS003G013082F00LogK : Rat) * L2.lo)) = N3.frac (4245010495935019371087468854455537232069034623325251542129135310580106198753689167889299514829058902211728706303342732150229391817382796333513256599317724523558091807855617726563) (2003553311456092920973217280593870353376402382781185461463242010639108297535918695575849555136609321418375854425546075315437445862386306275601448386914418688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5012505830717922706862886460785780589797332577458514293550214287068557859744003948755442543651394464493287009056863697194420151724103609339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (18189419195786875244176729724813837226510948094607483345794635970111806252788082096382182018414937279788700259135250229177144027987857865707749474837724445802496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4201755834226768181404824566431996399324029009854328652878560909095827244394046964264284046253850511631189759860242802939920270465195166978490128687514346980376576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((196988637050214299303822213443638373700847388838509661342677342223183591005528785775048229725147541866593787007572003748289690012826872200 : Int) * 18189419195786875244176729724813837226510948094607483345794635970111806252788082096382182018414937279788700259135250229177144027987857865707749474837724445802496 + (2365493092361739548273119128103858405040998021006026403877420478137928039152819754109322221627549304109867410683568865786492824554443359375 : Int) * 5012505830717922706862886460785780589797332577458514293550214287068557859744003948755442543651394464493287009056863697194420151724103609339) * (4201755834226768181404824566431996399324029009854328652878560909095827244394046964264284046253850511631189759860242802939920270465195166978490128687514346980376576 : Int) = (165126621884361795680094576174662410332427149631251614356510587246684918562543339678822876503958782656613447082875343855155544652158781169272589806762596720860425 : Int) * 5012505830717922706862886460785780589797332577458514293550214287068557859744003948755442543651394464493287009056863697194420151724103609339 * 18189419195786875244176729724813837226510948094607483345794635970111806252788082096382182018414937279788700259135250229177144027987857865707749474837724445802496 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogP6) / ((1 : Rat) - (q11EdgeS003G013082F00LogY ^ 2))))) = N3.frac (165126621884361795680094576174662410332427149631251614356510587246684918562543339678822876503958782656613447082875343855155544652158781169272589806762596720860425) (4201755834226768181404824566431996399324029009854328652878560909095827244394046964264284046253850511631189759860242802939920270465195166978490128687514346980376576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4201755834226768181404824566431996399324029009854328652878560909095827244394046964264284046253850511631189759860242802939920270465195166978490128687514346980376576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1143582111951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4201755834226768181404824566431996399324029009854328652878560909095827244394046964264284046253850511631189759860242802939920270465195166978490128687514346980376576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((165126621884361795680094576174662410332427149631251614356510587246684918562543339678822876503958782656613447082875343855155544652158781169272589806762596720860425 : Int) * 1143582111951 + (1 : Int) * 4201755834226768181404824566431996399324029009854328652878560909095827244394046964264284046253850511631189759860242802939920270465195166978490128687514346980376576) * (4201755834226768181404824566431996399324029009854328652878560909095827244394046964264284046253850511631189759860242802939920270465195166978490128687514346980376576 : Int) = (165126621888036001310207479040075853251720779770133514676633417017359557768388913945273522160193361536953038191106870411390789090990513479517007175001797177793801 : Int) * 4201755834226768181404824566431996399324029009854328652878560909095827244394046964264284046253850511631189759860242802939920270465195166978490128687514346980376576 * 1143582111951 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogP6) / ((1 : Rat) - (q11EdgeS003G013082F00LogY ^ 2))))) + ((q11EdgeS003G013082F00LogUp - q11EdgeS003G013082F00LogDown) / q11EdgeS003G013082F00LogDown)) = N3.frac (165126621888036001310207479040075853251720779770133514676633417017359557768388913945273522160193361536953038191106870411390789090990513479517007175001797177793801) (4201755834226768181404824566431996399324029009854328652878560909095827244394046964264284046253850511631189759860242802939920270465195166978490128687514346980376576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G013082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4201755834226768181404824566431996399324029009854328652878560909095827244394046964264284046253850511631189759860242802939920270465195166978490128687514346980376576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2003553311456092920973217280593870353376402382781185461463242010639108297535918695575849555136609321418375854425546075315437445862386306275601448386914418688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((165126621888036001310207479040075853251720779770133514676633417017359557768388913945273522160193361536953038191106870411390789090990513479517007175001797177793801 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 4201755834226768181404824566431996399324029009854328652878560909095827244394046964264284046253850511631189759860242802939920270465195166978490128687514346980376576) * (2003553311456092920973217280593870353376402382781185461463242010639108297535918695575849555136609321418375854425546075315437445862386306275601448386914418688000000000000000000000 : Int) = (4245010495936771368865317588441802829953599158883647820558750263566795961519131360565194180615566185660678019521166240350697251305940740409601941570449496941532609814210208638877 : Int) * 4201755834226768181404824566431996399324029009854328652878560909095827244394046964264284046253850511631189759860242802939920270465195166978490128687514346980376576 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogP6) / ((1 : Rat) - (q11EdgeS003G013082F00LogY ^ 2))))) + ((q11EdgeS003G013082F00LogUp - q11EdgeS003G013082F00LogDown) / q11EdgeS003G013082F00LogDown)) + ((q11EdgeS003G013082F00LogK : Rat) * L2.hi)) = N3.frac (4245010495936771368865317588441802829953599158883647820558750263566795961519131360565194180615566185660678019521166240350697251305940740409601941570449496941532609814210208638877) (2003553311456092920973217280593870353376402382781185461463242010639108297535918695575849555136609321418375854425546075315437445862386306275601448386914418688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2003553311456092920973217280593870353376402382781185461463242010639108297535918695575849555136609321418375854425546075315437445862386306275601448386914418688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2329580337904 : Int) * 2003553311456092920973217280593870353376402382781185461463242010639108297535918695575849555136609321418375854425546075315437445862386306275601448386914418688000000000000000000000 ≤ (4245010495935019371087468854455537232069034623325251542129135310580106198753689167889299514829058902211728706303342732150229391817382796333513256599317724523558091807855617726563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1155078726064790378229292639030376917985562361828312711309610663640914054444143205095182086345268958956659113460088649256455271461787460370698282784939232999780870519284603813888 rfl
  have hInt114 : (4245010495935019371087468854455537232069034623325251542129135310580106198753689167889299514829058902211728706303342732150229391817382796333513256599317724523558091807855617726563 : Int) * 1099511627776 < ((2329580337904 : Int)+1) * 2003553311456092920973217280593870353376402382781185461463242010639108297535918695575849555136609321418375854425546075315437445862386306275601448386914418688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 848474585391302542743924641563493435390840020952872750153631346998194243091775490480667468791340362461716740965457426058982174400598845904903165601975185688219129480715396186111 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogP6) / ((1 : Rat) - (q11EdgeS003G013082F00LogY ^ 2))))) + ((q11EdgeS003G013082F00LogK : Rat) * L2.lo))) = N3.frac (2329580337904) 1099511627776 := root129_rdn_cert (2329580337904 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2003553311456092920973217280593870353376402382781185461463242010639108297535918695575849555136609321418375854425546075315437445862386306275601448386914418688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2329580337906 : Int)-1) * 2003553311456092920973217280593870353376402382781185461463242010639108297535918695575849555136609321418375854425546075315437445862386306275601448386914418688000000000000000000000 < (4245010495936771368865317588441802829953599158883647820558750263566795961519131360565194180615566185660678019521166240350697251305940740409601941570449496941532609814210208638877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1077867343191093797995776115963921201342885179253581253151342573148426306411793685557451053842742410584681216409843284975809763595647566039459494677166548367739436368227626647551 rfl
  have hInt118 : (4245010495936771368865317588441802829953599158883647820558750263566795961519131360565194180615566185660678019521166240350697251305940740409601941570449496941532609814210208638877 : Int) * 1099511627776 ≤ (2329580337906 : Int) * 2003553311456092920973217280593870353376402382781185461463242010639108297535918695575849555136609321418375854425546075315437445862386306275601448386914418688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 925685968264999122977441164629949152033517203527604208311899437490681991124125010018398501293866910833694638015702790339627682266738740236141953709747870320260563631772373352448 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogP6) / ((1 : Rat) - (q11EdgeS003G013082F00LogY ^ 2))))) + ((q11EdgeS003G013082F00LogUp - q11EdgeS003G013082F00LogDown) / q11EdgeS003G013082F00LogDown)) + ((q11EdgeS003G013082F00LogK : Rat) * L2.hi))) = N3.frac (2329580337906) 1099511627776 := root129_rup_cert (2329580337906 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G013082F00LogPositive.lo = N3.frac (145598771119) (68719476736) := rfl
  have hBridge121 : q11EdgeS003G013082F00LogPositive.hi = N3.frac (1164790168953) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2329580337904 : Int) * 68719476736 = (145598771119 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogP6) / ((1 : Rat) - (q11EdgeS003G013082F00LogY ^ 2))))) + ((q11EdgeS003G013082F00LogK : Rat) * L2.lo))) = q11EdgeS003G013082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2329580337906 : Int) * 549755813888 = (1164790168953 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082F00LogY * q11EdgeS003G013082F00LogP6) / ((1 : Rat) - (q11EdgeS003G013082F00LogY ^ 2))))) + ((q11EdgeS003G013082F00LogUp - q11EdgeS003G013082F00LogDown) / q11EdgeS003G013082F00LogDown)) + ((q11EdgeS003G013082F00LogK : Rat) * L2.hi))) = q11EdgeS003G013082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G013082F00LogValue : QI := ⟨((145598771119 : Rat) / 68719476736), ((1164790168953 : Rat) / 549755813888)⟩
theorem q11EdgeS003G013082F00LogValue_exact : logI q11EdgeS003G013082F00LogArgument = q11EdgeS003G013082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G013082F00LogArgument q11EdgeS003G013082F00LogK q11EdgeS003G013082F00LogPositive q11EdgeS003G013082F00LogValue q11EdgeS003G013082F00LogK_exact q11EdgeS003G013082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F00LogArgument = N3.frac (13350569257882843998846098326648091306244121) (1604509416404629581060776268527628025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1604509416404629581060776268527628025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1604509416404629581060776268527628024999999 rfl
  have hInt7 : (0 : Int) * 1604509416404629581060776268527628025000000 < (13350569257882843998846098326648091306244121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13350569257882843998846098326648091306244120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G013082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082F00LogPositive.lo = N3.frac (145598771119) (68719476736) := rfl
  have hBridge10 : q11EdgeS003G013082F00LogPositive.hi = N3.frac (1164790168953) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G013082F00LogValue.lo = N3.frac (145598771119) (68719476736) := rfl
  have hBridge12 : q11EdgeS003G013082F00LogValue.hi = N3.frac (1164790168953) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (145598771119 : Int) * 68719476736 = (145598771119 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS003G013082F00LogPositive.lo = q11EdgeS003G013082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1164790168953 : Int) * 549755813888 = (1164790168953 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G013082F00LogPositive.hi = q11EdgeS003G013082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G013082F00AtanMagnitude : Rat := ((3638838971169049897989 : Rat) / 330787242475000000000)
def q11EdgeS003G013082F00AtanReduced : Rat := ((330787242475000000000 : Rat) / 3638838971169049897989)
def q11EdgeS003G013082F00AtanRatio : Rat := ((330787242475000000000 : Rat) / 3638838971169049897989)
def q11EdgeS003G013082F00AtanDown : Rat := ((12493834651 : Rat) / 137438953472)
def q11EdgeS003G013082F00AtanUp : Rat := ((99950677209 : Rat) / 1099511627776)
def q11EdgeS003G013082F00AtanIndex : Nat := 0
theorem q11EdgeS003G013082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G013082F00AtanArgument = q11EdgeS003G013082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G013082F00AtanArgument = N3.frac (3638838971169049897989) (330787242475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (0 : Int) * 330787242475000000000 ≤ (3638838971169049897989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3638838971169049897989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G013082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G013082F00AtanMagnitude = N3.frac (3638838971169049897989) (330787242475000000000) := rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3638838971169049897989 : Int) * 330787242475000000000 = (3638838971169049897989 : Int) * 330787242475000000000 := rfl
  have hBridge11 : q11EdgeS003G013082F00AtanArgument = q11EdgeS003G013082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G013082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G013082F00AtanMagnitude = q11EdgeS003G013082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G013082F00AtanMagnitude = N3.frac (3638838971169049897989) (330787242475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (1 : Int) * 330787242475000000000 < (3638838971169049897989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3308051728694049897988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G013082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3638838971169049897989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3638838971169049897989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 330787242475000000000 * (3638838971169049897989 : Int) = (330787242475000000000 : Int) * 1 * (3638838971169049897989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G013082F00AtanMagnitude) = N3.frac (330787242475000000000) (3638838971169049897989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G013082F00AtanReduced = N3.frac (330787242475000000000) (3638838971169049897989) := rfl
  have hInt14 : (3638838971169049897989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3638838971169049897989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (330787242475000000000 : Int) * 3638838971169049897989 = (330787242475000000000 : Int) * 3638838971169049897989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G013082F00AtanMagnitude) = q11EdgeS003G013082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G013082F00AtanIndex_exact : atIdx q11EdgeS003G013082F00AtanReduced = q11EdgeS003G013082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G013082F00AtanReduced = N3.frac (330787242475000000000) (3638838971169049897989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3638838971169049897989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3638838971169049897988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (330787242475000000000 : Int) * 8 < (1 : Int) * 3638838971169049897989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 992541031369049897988 rfl
  have hBridge13 : q11EdgeS003G013082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G013082F00AtanIndex]
theorem q11EdgeS003G013082F00AtanRatio_exact : (q11EdgeS003G013082F00AtanReduced - (q11EdgeS003G013082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G013082F00AtanReduced * ((q11EdgeS003G013082F00AtanIndex : Rat) / 4)) = q11EdgeS003G013082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G013082F00AtanReduced = N3.frac (330787242475000000000) (3638838971169049897989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G013082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G013082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G013082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G013082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3638838971169049897989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3638838971169049897989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((330787242475000000000 : Int) * 1 - (0 : Int) * 3638838971169049897989) * (3638838971169049897989 : Int) = (330787242475000000000 : Int) * 3638838971169049897989 * 1 := rfl
  have hBridge16 : (q11EdgeS003G013082F00AtanReduced - ((q11EdgeS003G013082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (330787242475000000000) (3638838971169049897989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3638838971169049897989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (330787242475000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3638838971169049897989 * 1 := rfl
  have hBridge22 : (q11EdgeS003G013082F00AtanReduced * ((q11EdgeS003G013082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G013082F00AtanReduced * ((q11EdgeS003G013082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3638838971169049897989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3638838971169049897989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (330787242475000000000 : Int) * 1 * (3638838971169049897989 : Int) = (330787242475000000000 : Int) * 3638838971169049897989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G013082F00AtanReduced - ((q11EdgeS003G013082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082F00AtanReduced * ((q11EdgeS003G013082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (330787242475000000000) (3638838971169049897989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G013082F00AtanRatio = N3.frac (330787242475000000000) (3638838971169049897989) := rfl
  have hInt35 : (3638838971169049897989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3638838971169049897989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (330787242475000000000 : Int) * 3638838971169049897989 = (330787242475000000000 : Int) * 3638838971169049897989 := rfl
  have hBridge38 : ((q11EdgeS003G013082F00AtanReduced - ((q11EdgeS003G013082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082F00AtanReduced * ((q11EdgeS003G013082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G013082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G013082F00AtanDown_exact : rdn q11EdgeS003G013082F00AtanRatio = q11EdgeS003G013082F00AtanDown := by
  have hBridge1 : q11EdgeS003G013082F00AtanRatio = N3.frac (330787242475000000000) (3638838971169049897989) := rfl
  have hInt2 : 0 < (3638838971169049897989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (99950677208 : Int) * 3638838971169049897989 ≤ (330787242475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2013132231656132665288 rfl
  have hInt4 : (330787242475000000000 : Int) * 1099511627776 < ((99950677208 : Int)+1) * 3638838971169049897989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1625706739512917232700 rfl
  have hBridge5 : (rdn q11EdgeS003G013082F00AtanRatio) = N3.frac (99950677208) 1099511627776 := root129_rdn_cert (99950677208 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082F00AtanDown = N3.frac (12493834651) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99950677208 : Int) * 137438953472 = (12493834651 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G013082F00AtanRatio) = q11EdgeS003G013082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G013082F00AtanUp_exact : rup q11EdgeS003G013082F00AtanRatio = q11EdgeS003G013082F00AtanUp := by
  have hBridge1 : q11EdgeS003G013082F00AtanRatio = N3.frac (330787242475000000000) (3638838971169049897989) := rfl
  have hInt2 : 0 < (3638838971169049897989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((99950677209 : Int)-1) * 3638838971169049897989 < (330787242475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2013132231656132665287 rfl
  have hInt4 : (330787242475000000000 : Int) * 1099511627776 ≤ (99950677209 : Int) * 3638838971169049897989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1625706739512917232701 rfl
  have hBridge5 : (rup q11EdgeS003G013082F00AtanRatio) = N3.frac (99950677209) 1099511627776 := root129_rup_cert (99950677209 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082F00AtanUp = N3.frac (99950677209) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99950677209 : Int) * 1099511627776 = (99950677209 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G013082F00AtanRatio) = q11EdgeS003G013082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G013082F00AtanH0 : Rat := ((8310164317696581330951336087082328521850046656230614647381761558095068085870988464172227905396765742253539957009757 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS003G013082F00AtanH1 : Rat := ((146323716196274377995918281457605051999442782009331040063979757626413278449141315043306359003 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS003G013082F00AtanH2 : Rat := ((4643416806381198003329301030916464445987575761075467537742725402450477 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS003G013082F00AtanH3 : Rat := ((35098875691659707632590847299823936771884265039 : Rat) / (693 * 2 ^ 148))
def q11EdgeS003G013082F00AtanH4 : Rat := ((206379262107685634776415 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G013082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082F00AtanP1 : Rat := ((156095904286528291801 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G013082F00AtanP2 : Rat := ((24365931335029001542604228210399003823601 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G013082F00AtanP3 : Rat := ((3803422085524807545576520763521518136670056420512462058595401 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G013082F00AtanP4 : Rat := ((593698609823348181416408244399977545100536871697208632817878380019668217924607201 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G013082F00AtanP5 : Rat := ((92673921374030263202262598130370739422947964073322062471728286352442969617015228149712214706433859001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G013082F00AtanP6 : Rat := ((14466019560657876443716189218771660825900765062675298230308589775905961695590990947430692000384218606548676207945018350801 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G013082F00AtanH6_exact : hsum (-q11EdgeS003G013082F00AtanDown ^ 2) 6 0 = q11EdgeS003G013082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G013082F00AtanDown = N3.frac (12493834651) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12493834651 : Int) * (12493834651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156095904286528291801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F00AtanDown ^ 2) = (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) := pow_two q11EdgeS003G013082F00AtanDown
  have hBridge8 : (q11EdgeS003G013082F00AtanDown ^ 2) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F00AtanDown ^ 2)) = N3.frac (-156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G013082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G013082F00AtanH5_exact : hsum (-q11EdgeS003G013082F00AtanDown ^ 2) 5 1 = q11EdgeS003G013082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G013082F00AtanDown = N3.frac (12493834651) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12493834651 : Int) * (12493834651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156095904286528291801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F00AtanDown ^ 2) = (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) := pow_two q11EdgeS003G013082F00AtanDown
  have hBridge8 : (q11EdgeS003G013082F00AtanDown ^ 2) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F00AtanDown ^ 2)) = N3.frac (-156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-156095904286528291801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F00AtanDown ^ 2)) * q11EdgeS003G013082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082F00AtanDown ^ 2)) * q11EdgeS003G013082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082F00AtanDown ^ 2)) * q11EdgeS003G013082F00AtanH6)) = q11EdgeS003G013082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F00AtanDown ^ 2) 5 0 q11EdgeS003G013082F00AtanH6 q11EdgeS003G013082F00AtanH5 q11EdgeS003G013082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b1962780a3af02aa : q11EdgeS003G013082F00AtanH4 = N3.frac (206379262107685634776415) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G013082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F00AtanH4_exact : hsum (-q11EdgeS003G013082F00AtanDown ^ 2) 4 2 = q11EdgeS003G013082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G013082F00AtanDown = N3.frac (12493834651) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12493834651 : Int) * (12493834651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156095904286528291801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F00AtanDown ^ 2) = (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) := pow_two q11EdgeS003G013082F00AtanDown
  have hBridge8 : (q11EdgeS003G013082F00AtanDown ^ 2) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F00AtanDown ^ 2)) = N3.frac (-156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F00AtanH4 = N3.frac (206379262107685634776415) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b1962780a3af02aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-156095904286528291801 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-156095904286528291801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F00AtanDown ^ 2)) * q11EdgeS003G013082F00AtanH5) = N3.frac (-156095904286528291801) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-156095904286528291801 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206379262107685634776415 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082F00AtanDown ^ 2)) * q11EdgeS003G013082F00AtanH5)) = N3.frac (206379262107685634776415) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206379262107685634776415 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206379262107685634776415 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082F00AtanDown ^ 2)) * q11EdgeS003G013082F00AtanH5)) = q11EdgeS003G013082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F00AtanDown ^ 2) 4 1 q11EdgeS003G013082F00AtanH5 q11EdgeS003G013082F00AtanH4 q11EdgeS003G013082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0d3f3873ec8b3c01 : q11EdgeS003G013082F00AtanH3 = N3.frac (35098875691659707632590847299823936771884265039) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G013082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F00AtanH3_exact : hsum (-q11EdgeS003G013082F00AtanDown ^ 2) 3 3 = q11EdgeS003G013082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G013082F00AtanDown = N3.frac (12493834651) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12493834651 : Int) * (12493834651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156095904286528291801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F00AtanDown ^ 2) = (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) := pow_two q11EdgeS003G013082F00AtanDown
  have hBridge8 : (q11EdgeS003G013082F00AtanDown ^ 2) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F00AtanDown ^ 2)) = N3.frac (-156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F00AtanH3 = N3.frac (35098875691659707632590847299823936771884265039) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0d3f3873ec8b3c01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F00AtanH4 = N3.frac (206379262107685634776415) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b1962780a3af02aa
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-156095904286528291801 : Int) * (206379262107685634776415 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-32214957544685631943104349150152550512673415 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F00AtanDown ^ 2)) * q11EdgeS003G013082F00AtanH4) = N3.frac (-32214957544685631943104349150152550512673415) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-32214957544685631943104349150152550512673415 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35098875691659707632590847299823936771884265039 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082F00AtanDown ^ 2)) * q11EdgeS003G013082F00AtanH4)) = N3.frac (35098875691659707632590847299823936771884265039) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35098875691659707632590847299823936771884265039 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35098875691659707632590847299823936771884265039 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082F00AtanDown ^ 2)) * q11EdgeS003G013082F00AtanH4)) = q11EdgeS003G013082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F00AtanDown ^ 2) 3 2 q11EdgeS003G013082F00AtanH4 q11EdgeS003G013082F00AtanH3 q11EdgeS003G013082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_18df948608b6f04a : q11EdgeS003G013082F00AtanH2 = N3.frac (4643416806381198003329301030916464445987575761075467537742725402450477) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G013082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F00AtanH2_exact : hsum (-q11EdgeS003G013082F00AtanDown ^ 2) 2 4 = q11EdgeS003G013082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G013082F00AtanDown = N3.frac (12493834651) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12493834651 : Int) * (12493834651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156095904286528291801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F00AtanDown ^ 2) = (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) := pow_two q11EdgeS003G013082F00AtanDown
  have hBridge8 : (q11EdgeS003G013082F00AtanDown ^ 2) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F00AtanDown ^ 2)) = N3.frac (-156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F00AtanH2 = N3.frac (4643416806381198003329301030916464445987575761075467537742725402450477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_18df948608b6f04a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F00AtanH3 = N3.frac (35098875691659707632590847299823936771884265039) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0d3f3873ec8b3c01
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-156095904286528291801 : Int) * (35098875691659707632590847299823936771884265039 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-5478790740530068219351866581937313644011902025937328921695014645239 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F00AtanDown ^ 2)) * q11EdgeS003G013082F00AtanH3) = N3.frac (-5478790740530068219351866581937313644011902025937328921695014645239) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-5478790740530068219351866581937313644011902025937328921695014645239 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4643416806381198003329301030916464445987575761075467537742725402450477 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082F00AtanDown ^ 2)) * q11EdgeS003G013082F00AtanH3)) = N3.frac (4643416806381198003329301030916464445987575761075467537742725402450477) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4643416806381198003329301030916464445987575761075467537742725402450477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4643416806381198003329301030916464445987575761075467537742725402450477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082F00AtanDown ^ 2)) * q11EdgeS003G013082F00AtanH3)) = q11EdgeS003G013082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F00AtanDown ^ 2) 2 3 q11EdgeS003G013082F00AtanH3 q11EdgeS003G013082F00AtanH2 q11EdgeS003G013082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_26de1c09487467a6 : q11EdgeS003G013082F00AtanH1 = N3.frac (146323716196274377995918281457605051999442782009331040063979757626413278449141315043306359003) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G013082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F00AtanH1_exact : hsum (-q11EdgeS003G013082F00AtanDown ^ 2) 1 5 = q11EdgeS003G013082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G013082F00AtanDown = N3.frac (12493834651) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12493834651 : Int) * (12493834651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156095904286528291801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F00AtanDown ^ 2) = (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) := pow_two q11EdgeS003G013082F00AtanDown
  have hBridge8 : (q11EdgeS003G013082F00AtanDown ^ 2) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F00AtanDown ^ 2)) = N3.frac (-156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F00AtanH1 = N3.frac (146323716196274377995918281457605051999442782009331040063979757626413278449141315043306359003) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_26de1c09487467a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F00AtanH2 = N3.frac (4643416806381198003329301030916464445987575761075467537742725402450477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_18df948608b6f04a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-156095904286528291801 : Int) * (4643416806381198003329301030916464445987575761075467537742725402450477 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-724818345371336356585141674446934001460092658428733028816631061356121627524553434307639077 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F00AtanDown ^ 2)) * q11EdgeS003G013082F00AtanH2) = N3.frac (-724818345371336356585141674446934001460092658428733028816631061356121627524553434307639077) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-724818345371336356585141674446934001460092658428733028816631061356121627524553434307639077 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146323716196274377995918281457605051999442782009331040063979757626413278449141315043306359003 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082F00AtanDown ^ 2)) * q11EdgeS003G013082F00AtanH2)) = N3.frac (146323716196274377995918281457605051999442782009331040063979757626413278449141315043306359003) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146323716196274377995918281457605051999442782009331040063979757626413278449141315043306359003 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146323716196274377995918281457605051999442782009331040063979757626413278449141315043306359003 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082F00AtanDown ^ 2)) * q11EdgeS003G013082F00AtanH2)) = q11EdgeS003G013082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F00AtanDown ^ 2) 1 4 q11EdgeS003G013082F00AtanH2 q11EdgeS003G013082F00AtanH1 q11EdgeS003G013082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7a91629ef7e86e39 : q11EdgeS003G013082F00AtanH0 = N3.frac (8310164317696581330951336087082328521850046656230614647381761558095068085870988464172227905396765742253539957009757) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G013082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F00AtanH0_exact : hsum (-q11EdgeS003G013082F00AtanDown ^ 2) 0 6 = q11EdgeS003G013082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G013082F00AtanDown = N3.frac (12493834651) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12493834651 : Int) * (12493834651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156095904286528291801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F00AtanDown ^ 2) = (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) := pow_two q11EdgeS003G013082F00AtanDown
  have hBridge8 : (q11EdgeS003G013082F00AtanDown ^ 2) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F00AtanDown ^ 2)) = N3.frac (-156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F00AtanH0 = N3.frac (8310164317696581330951336087082328521850046656230614647381761558095068085870988464172227905396765742253539957009757) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_7a91629ef7e86e39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F00AtanH1 = N3.frac (146323716196274377995918281457605051999442782009331040063979757626413278449141315043306359003) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_26de1c09487467a6
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-156095904286528291801 : Int) * (146323716196274377995918281457605051999442782009331040063979757626413278449141315043306359003 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-22840532798222774917003387221725545203255136503929585067019975456654688679660630587930332712135179096250447434403 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F00AtanDown ^ 2)) * q11EdgeS003G013082F00AtanH1) = N3.frac (-22840532798222774917003387221725545203255136503929585067019975456654688679660630587930332712135179096250447434403) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-22840532798222774917003387221725545203255136503929585067019975456654688679660630587930332712135179096250447434403 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8310164317696581330951336087082328521850046656230614647381761558095068085870988464172227905396765742253539957009757 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082F00AtanDown ^ 2)) * q11EdgeS003G013082F00AtanH1)) = N3.frac (8310164317696581330951336087082328521850046656230614647381761558095068085870988464172227905396765742253539957009757) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8310164317696581330951336087082328521850046656230614647381761558095068085870988464172227905396765742253539957009757 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8310164317696581330951336087082328521850046656230614647381761558095068085870988464172227905396765742253539957009757 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082F00AtanDown ^ 2)) * q11EdgeS003G013082F00AtanH1)) = q11EdgeS003G013082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F00AtanDown ^ 2) 0 5 q11EdgeS003G013082F00AtanH1 q11EdgeS003G013082F00AtanH0 q11EdgeS003G013082F00AtanH1_exact hBridge33
theorem q11EdgeS003G013082F00AtanP0_exact : (q11EdgeS003G013082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G013082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G013082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c665b6edbca0388f : q11EdgeS003G013082F00AtanP1 = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G013082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F00AtanP1_exact : (q11EdgeS003G013082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G013082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G013082F00AtanP1 = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c665b6edbca0388f
  have hBridge2 : q11EdgeS003G013082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082F00AtanDown = N3.frac (12493834651) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12493834651 : Int) * (12493834651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156095904286528291801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F00AtanDown ^ 2) = (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) := pow_two q11EdgeS003G013082F00AtanDown
  have hBridge10 : (q11EdgeS003G013082F00AtanDown ^ 2) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (156095904286528291801 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156095904286528291801 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F00AtanP0 * (q11EdgeS003G013082F00AtanDown ^ 2)) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (156095904286528291801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (156095904286528291801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F00AtanP0 * (q11EdgeS003G013082F00AtanDown ^ 2)) = q11EdgeS003G013082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F00AtanDown ^ 2) 0 q11EdgeS003G013082F00AtanP0 q11EdgeS003G013082F00AtanP1 q11EdgeS003G013082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_48c13b5054cd2130 : q11EdgeS003G013082F00AtanP2 = N3.frac (24365931335029001542604228210399003823601) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G013082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F00AtanP2_exact : (q11EdgeS003G013082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G013082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G013082F00AtanP2 = N3.frac (24365931335029001542604228210399003823601) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_48c13b5054cd2130
  have hBridge2 : q11EdgeS003G013082F00AtanP1 = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c665b6edbca0388f
  have hBridge3 : q11EdgeS003G013082F00AtanDown = N3.frac (12493834651) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12493834651 : Int) * (12493834651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156095904286528291801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F00AtanDown ^ 2) = (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) := pow_two q11EdgeS003G013082F00AtanDown
  have hBridge10 : (q11EdgeS003G013082F00AtanDown ^ 2) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (156095904286528291801 : Int) * (156095904286528291801 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (24365931335029001542604228210399003823601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F00AtanP1 * (q11EdgeS003G013082F00AtanDown ^ 2)) = N3.frac (24365931335029001542604228210399003823601) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24365931335029001542604228210399003823601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (24365931335029001542604228210399003823601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F00AtanP1 * (q11EdgeS003G013082F00AtanDown ^ 2)) = q11EdgeS003G013082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F00AtanDown ^ 2) 1 q11EdgeS003G013082F00AtanP1 q11EdgeS003G013082F00AtanP2 q11EdgeS003G013082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3b97eb1a5a250f38 : q11EdgeS003G013082F00AtanP3 = N3.frac (3803422085524807545576520763521518136670056420512462058595401) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G013082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F00AtanP3_exact : (q11EdgeS003G013082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G013082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G013082F00AtanP3 = N3.frac (3803422085524807545576520763521518136670056420512462058595401) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3b97eb1a5a250f38
  have hBridge2 : q11EdgeS003G013082F00AtanP2 = N3.frac (24365931335029001542604228210399003823601) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_48c13b5054cd2130
  have hBridge3 : q11EdgeS003G013082F00AtanDown = N3.frac (12493834651) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12493834651 : Int) * (12493834651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156095904286528291801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F00AtanDown ^ 2) = (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) := pow_two q11EdgeS003G013082F00AtanDown
  have hBridge10 : (q11EdgeS003G013082F00AtanDown ^ 2) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24365931335029001542604228210399003823601 : Int) * (156095904286528291801 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (3803422085524807545576520763521518136670056420512462058595401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F00AtanP2 * (q11EdgeS003G013082F00AtanDown ^ 2)) = N3.frac (3803422085524807545576520763521518136670056420512462058595401) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3803422085524807545576520763521518136670056420512462058595401 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (3803422085524807545576520763521518136670056420512462058595401 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F00AtanP2 * (q11EdgeS003G013082F00AtanDown ^ 2)) = q11EdgeS003G013082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F00AtanDown ^ 2) 2 q11EdgeS003G013082F00AtanP2 q11EdgeS003G013082F00AtanP3 q11EdgeS003G013082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_35b8717e8540c34c : q11EdgeS003G013082F00AtanP4 = N3.frac (593698609823348181416408244399977545100536871697208632817878380019668217924607201) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G013082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F00AtanP4_exact : (q11EdgeS003G013082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G013082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G013082F00AtanP4 = N3.frac (593698609823348181416408244399977545100536871697208632817878380019668217924607201) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_35b8717e8540c34c
  have hBridge2 : q11EdgeS003G013082F00AtanP3 = N3.frac (3803422085524807545576520763521518136670056420512462058595401) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3b97eb1a5a250f38
  have hBridge3 : q11EdgeS003G013082F00AtanDown = N3.frac (12493834651) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12493834651 : Int) * (12493834651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156095904286528291801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F00AtanDown ^ 2) = (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) := pow_two q11EdgeS003G013082F00AtanDown
  have hBridge10 : (q11EdgeS003G013082F00AtanDown ^ 2) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3803422085524807545576520763521518136670056420512462058595401 : Int) * (156095904286528291801 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (593698609823348181416408244399977545100536871697208632817878380019668217924607201 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F00AtanP3 * (q11EdgeS003G013082F00AtanDown ^ 2)) = N3.frac (593698609823348181416408244399977545100536871697208632817878380019668217924607201) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (593698609823348181416408244399977545100536871697208632817878380019668217924607201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (593698609823348181416408244399977545100536871697208632817878380019668217924607201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F00AtanP3 * (q11EdgeS003G013082F00AtanDown ^ 2)) = q11EdgeS003G013082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F00AtanDown ^ 2) 3 q11EdgeS003G013082F00AtanP3 q11EdgeS003G013082F00AtanP4 q11EdgeS003G013082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e55965fa90455d2a : q11EdgeS003G013082F00AtanP5 = N3.frac (92673921374030263202262598130370739422947964073322062471728286352442969617015228149712214706433859001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G013082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F00AtanP5_exact : (q11EdgeS003G013082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G013082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G013082F00AtanP5 = N3.frac (92673921374030263202262598130370739422947964073322062471728286352442969617015228149712214706433859001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e55965fa90455d2a
  have hBridge2 : q11EdgeS003G013082F00AtanP4 = N3.frac (593698609823348181416408244399977545100536871697208632817878380019668217924607201) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_35b8717e8540c34c
  have hBridge3 : q11EdgeS003G013082F00AtanDown = N3.frac (12493834651) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12493834651 : Int) * (12493834651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156095904286528291801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F00AtanDown ^ 2) = (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) := pow_two q11EdgeS003G013082F00AtanDown
  have hBridge10 : (q11EdgeS003G013082F00AtanDown ^ 2) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (593698609823348181416408244399977545100536871697208632817878380019668217924607201 : Int) * (156095904286528291801 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (92673921374030263202262598130370739422947964073322062471728286352442969617015228149712214706433859001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F00AtanP4 * (q11EdgeS003G013082F00AtanDown ^ 2)) = N3.frac (92673921374030263202262598130370739422947964073322062471728286352442969617015228149712214706433859001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92673921374030263202262598130370739422947964073322062471728286352442969617015228149712214706433859001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (92673921374030263202262598130370739422947964073322062471728286352442969617015228149712214706433859001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F00AtanP4 * (q11EdgeS003G013082F00AtanDown ^ 2)) = q11EdgeS003G013082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F00AtanDown ^ 2) 4 q11EdgeS003G013082F00AtanP4 q11EdgeS003G013082F00AtanP5 q11EdgeS003G013082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4063b2e597f12545 : q11EdgeS003G013082F00AtanP6 = N3.frac (14466019560657876443716189218771660825900765062675298230308589775905961695590990947430692000384218606548676207945018350801) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G013082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F00AtanP6_exact : (q11EdgeS003G013082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G013082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G013082F00AtanP6 = N3.frac (14466019560657876443716189218771660825900765062675298230308589775905961695590990947430692000384218606548676207945018350801) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_4063b2e597f12545
  have hBridge2 : q11EdgeS003G013082F00AtanP5 = N3.frac (92673921374030263202262598130370739422947964073322062471728286352442969617015228149712214706433859001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e55965fa90455d2a
  have hBridge3 : q11EdgeS003G013082F00AtanDown = N3.frac (12493834651) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12493834651 : Int) * (12493834651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (156095904286528291801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F00AtanDown ^ 2) = (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanDown) := pow_two q11EdgeS003G013082F00AtanDown
  have hBridge10 : (q11EdgeS003G013082F00AtanDown ^ 2) = N3.frac (156095904286528291801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92673921374030263202262598130370739422947964073322062471728286352442969617015228149712214706433859001 : Int) * (156095904286528291801 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (14466019560657876443716189218771660825900765062675298230308589775905961695590990947430692000384218606548676207945018350801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F00AtanP5 * (q11EdgeS003G013082F00AtanDown ^ 2)) = N3.frac (14466019560657876443716189218771660825900765062675298230308589775905961695590990947430692000384218606548676207945018350801) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14466019560657876443716189218771660825900765062675298230308589775905961695590990947430692000384218606548676207945018350801 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (14466019560657876443716189218771660825900765062675298230308589775905961695590990947430692000384218606548676207945018350801 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F00AtanP5 * (q11EdgeS003G013082F00AtanDown ^ 2)) = q11EdgeS003G013082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F00AtanDown ^ 2) 5 q11EdgeS003G013082F00AtanP5 q11EdgeS003G013082F00AtanP6 q11EdgeS003G013082F00AtanP5_exact hBridge19
def q11EdgeS003G013082F00AtanSeries : QI := ⟨((25495785497901862934723707998105329212650493234820999261657345023054467095494794489641911686496584773835704460954623121303564054391855805839779939229 : Rat) / (45045 * 2 ^ 481)), ((25495785498158900203844083978690899855886503608153896370284661231274341912913327979397013994689161666854536212345874744409001479594588116546544614499 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS003G013082F00AtanShifted : QI := ⟨((25495785497901862934723707998105329212650493234820999261657345023054467095494794489641911686496584773835704460954623121303564054391855805839779939229 : Rat) / (45045 * 2 ^ 481)), ((25495785498158900203844083978690899855886503608153896370284661231274341912913327979397013994689161666854536212345874744409001479594588116546544614499 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS003G013082F00AtanPositive : QI := ⟨((7939764887754653894431855557836901064207315537191151654358473708238445737843340380147272582826236696669182026317871967552694899017792833169481416441692917194262889 : Rat) / (859165191650390625 * 2 ^ 481)), ((7939764887759556491297062612262625271968352426181424727002741214677336406184462830827401653259737755564331708086598346594640956648834739983866243405398655416694423 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS003G013082F00AtanValue : QI := ⟨((1627432110975 : Rat) / 1099511627776), ((1627432110977 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4bb695c2e750fffa : q11EdgeS003G013082F00AtanSeries.lo = N3.frac (25495785497901862934723707998105329212650493234820999261657345023054467095494794489641911686496584773835704460954623121303564054391855805839779939229) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G013082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d63fc8305537522 : q11EdgeS003G013082F00AtanSeries.hi = N3.frac (25495785498158900203844083978690899855886503608153896370284661231274341912913327979397013994689161666854536212345874744409001479594588116546544614499) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G013082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F00AtanSeries_exact : atser q11EdgeS003G013082F00AtanRatio = q11EdgeS003G013082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G013082F00AtanRatio q11EdgeS003G013082F00AtanDown q11EdgeS003G013082F00AtanUp q11EdgeS003G013082F00AtanH0 q11EdgeS003G013082F00AtanP6 q11EdgeS003G013082F00AtanSeries
    q11EdgeS003G013082F00AtanDown_exact q11EdgeS003G013082F00AtanUp_exact q11EdgeS003G013082F00AtanH0_exact q11EdgeS003G013082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F00AtanDown = N3.frac (12493834651) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G013082F00AtanUp = N3.frac (99950677209) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G013082F00AtanH0 = N3.frac (8310164317696581330951336087082328521850046656230614647381761558095068085870988464172227905396765742253539957009757) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_7a91629ef7e86e39
  have hBridge7 : q11EdgeS003G013082F00AtanP6 = N3.frac (14466019560657876443716189218771660825900765062675298230308589775905961695590990947430692000384218606548676207945018350801) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_4063b2e597f12545
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (12493834651 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12493834651 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G013082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (12493834651 : Int) * (8310164317696581330951336087082328521850046656230614647381761558095068085870988464172227905396765742253539957009757 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (103825818907941320336879501599535949576055723539580738328486398979947911203459199189296253036315261733897012342301552351689807 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanH0) = N3.frac (103825818907941320336879501599535949576055723539580738328486398979947911203459199189296253036315261733897012342301552351689807) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12493834651 : Int) * (14466019560657876443716189218771660825900765062675298230308589775905961695590990947430692000384218606548676207945018350801 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (180736056448991173068577976071161995683458256827462827791588437365158229149853436622436899135308855740056786325002751774068407405451 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanP6) = N3.frac (180736056448991173068577976071161995683458256827462827791588437365158229149853436622436899135308855740056786325002751774068407405451) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (180736056448991173068577976071161995683458256827462827791588437365158229149853436622436899135308855740056786325002751774068407405451 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (180736056448991173068577976071161995683458256827462827791588437365158229149853436622436899135308855740056786325002751774068407405451 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanP6) / (13 : Rat)) = N3.frac (180736056448991173068577976071161995683458256827462827791588437365158229149853436622436899135308855740056786325002751774068407405451) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((103825818907941320336879501599535949576055723539580738328486398979947911203459199189296253036315261733897012342301552351689807 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (180736056448991173068577976071161995683458256827462827791588437365158229149853436622436899135308855740056786325002751774068407405451 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (25495785497901862934723707998105329212650493234820999261657345023054467095494794489641911686496584773835704460954623121303564054391855805839779939229 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanH0) - ((q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanP6) / (13 : Rat))) = N3.frac (25495785497901862934723707998105329212650493234820999261657345023054467095494794489641911686496584773835704460954623121303564054391855805839779939229) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((103825818907941320336879501599535949576055723539580738328486398979947911203459199189296253036315261733897012342301552351689807 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (180736056448991173068577976071161995683458256827462827791588437365158229149853436622436899135308855740056786325002751774068407405451 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (25495785497903115435594899506934694458024666387451085627377159340451062803365735036169920170812378261546712151324901714832796323461650099903099714659 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanH0) + ((q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanP6) / (13 : Rat))) = N3.frac (25495785497903115435594899506934694458024666387451085627377159340451062803365735036169920170812378261546712151324901714832796323461650099903099714659) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((99950677209 : Int) * 137438953472 - (12493834651 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS003G013082F00AtanUp - q11EdgeS003G013082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((25495785497903115435594899506934694458024666387451085627377159340451062803365735036169920170812378261546712151324901714832796323461650099903099714659 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (25495785498158900203844083978690899855886503608153896370284661231274341912913327979397013994689161666854536212345874744409001479594588116546544614499 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanH0) + ((q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G013082F00AtanUp - q11EdgeS003G013082F00AtanDown)) = N3.frac (25495785498158900203844083978690899855886503608153896370284661231274341912913327979397013994689161666854536212345874744409001479594588116546544614499) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G013082F00AtanSeries.lo = N3.frac (25495785497901862934723707998105329212650493234820999261657345023054467095494794489641911686496584773835704460954623121303564054391855805839779939229) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4bb695c2e750fffa
  have hBridge52 : q11EdgeS003G013082F00AtanSeries.hi = N3.frac (25495785498158900203844083978690899855886503608153896370284661231274341912913327979397013994689161666854536212345874744409001479594588116546544614499) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6d63fc8305537522
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (25495785497901862934723707998105329212650493234820999261657345023054467095494794489641911686496584773835704460954623121303564054391855805839779939229 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (25495785497901862934723707998105329212650493234820999261657345023054467095494794489641911686496584773835704460954623121303564054391855805839779939229 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanH0) - ((q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanP6) / (13 : Rat))) = q11EdgeS003G013082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (25495785498158900203844083978690899855886503608153896370284661231274341912913327979397013994689161666854536212345874744409001479594588116546544614499 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (25495785498158900203844083978690899855886503608153896370284661231274341912913327979397013994689161666854536212345874744409001479594588116546544614499 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanH0) + ((q11EdgeS003G013082F00AtanDown * q11EdgeS003G013082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G013082F00AtanUp - q11EdgeS003G013082F00AtanDown)) = q11EdgeS003G013082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6f1ac77583560b93 : q11EdgeS003G013082F00AtanShifted.lo = N3.frac (25495785497901862934723707998105329212650493234820999261657345023054467095494794489641911686496584773835704460954623121303564054391855805839779939229) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G013082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aad26c8aadecf62c : q11EdgeS003G013082F00AtanShifted.hi = N3.frac (25495785498158900203844083978690899855886503608153896370284661231274341912913327979397013994689161666854536212345874744409001479594588116546544614499) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G013082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F00AtanShifted_exact : atanS q11EdgeS003G013082F00AtanReduced = q11EdgeS003G013082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G013082F00AtanReduced q11EdgeS003G013082F00AtanRatio q11EdgeS003G013082F00AtanIndex q11EdgeS003G013082F00AtanSeries q11EdgeS003G013082F00AtanShifted
    q11EdgeS003G013082F00AtanIndex_exact q11EdgeS003G013082F00AtanRatio_exact q11EdgeS003G013082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F00AtanSeries.lo = N3.frac (25495785497901862934723707998105329212650493234820999261657345023054467095494794489641911686496584773835704460954623121303564054391855805839779939229) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4bb695c2e750fffa
  have hBridge5 : q11EdgeS003G013082F00AtanSeries.hi = N3.frac (25495785498158900203844083978690899855886503608153896370284661231274341912913327979397013994689161666854536212345874744409001479594588116546544614499) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6d63fc8305537522
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (25495785497901862934723707998105329212650493234820999261657345023054467095494794489641911686496584773835704460954623121303564054391855805839779939229 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (25495785497901862934723707998105329212650493234820999261657345023054467095494794489641911686496584773835704460954623121303564054391855805839779939229 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G013082F00AtanSeries.lo) = N3.frac (25495785497901862934723707998105329212650493234820999261657345023054467095494794489641911686496584773835704460954623121303564054391855805839779939229) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (25495785498158900203844083978690899855886503608153896370284661231274341912913327979397013994689161666854536212345874744409001479594588116546544614499 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (25495785498158900203844083978690899855886503608153896370284661231274341912913327979397013994689161666854536212345874744409001479594588116546544614499 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G013082F00AtanSeries.hi) = N3.frac (25495785498158900203844083978690899855886503608153896370284661231274341912913327979397013994689161666854536212345874744409001479594588116546544614499) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G013082F00AtanShifted.lo = N3.frac (25495785497901862934723707998105329212650493234820999261657345023054467095494794489641911686496584773835704460954623121303564054391855805839779939229) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6f1ac77583560b93
  have hBridge17 : q11EdgeS003G013082F00AtanShifted.hi = N3.frac (25495785498158900203844083978690899855886503608153896370284661231274341912913327979397013994689161666854536212345874744409001479594588116546544614499) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aad26c8aadecf62c
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (25495785497901862934723707998105329212650493234820999261657345023054467095494794489641911686496584773835704460954623121303564054391855805839779939229 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (25495785497901862934723707998105329212650493234820999261657345023054467095494794489641911686496584773835704460954623121303564054391855805839779939229 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G013082F00AtanSeries.lo) = q11EdgeS003G013082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (25495785498158900203844083978690899855886503608153896370284661231274341912913327979397013994689161666854536212345874744409001479594588116546544614499 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (25495785498158900203844083978690899855886503608153896370284661231274341912913327979397013994689161666854536212345874744409001479594588116546544614499 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G013082F00AtanSeries.hi) = q11EdgeS003G013082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G013082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6a13c4711b42fddf : q11EdgeS003G013082F00AtanPositive.lo = N3.frac (7939764887754653894431855557836901064207315537191151654358473708238445737843340380147272582826236696669182026317871967552694899017792833169481416441692917194262889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G013082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c2914190638a19e : q11EdgeS003G013082F00AtanPositive.hi = N3.frac (7939764887759556491297062612262625271968352426181424727002741214677336406184462830827401653259737755564331708086598346594640956648834739983866243405398655416694423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G013082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F00AtanPositive_exact : atanP q11EdgeS003G013082F00AtanMagnitude = q11EdgeS003G013082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G013082F00AtanMagnitude q11EdgeS003G013082F00AtanReduced q11EdgeS003G013082F00AtanShifted q11EdgeS003G013082F00AtanPositive
    q11EdgeS003G013082F00AtanReduced_exact q11EdgeS003G013082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F00AtanMagnitude = N3.frac (3638838971169049897989) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (1 : Int) * 330787242475000000000 < (3638838971169049897989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3308051728694049897988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G013082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G013082F00AtanShifted.lo = N3.frac (25495785497901862934723707998105329212650493234820999261657345023054467095494794489641911686496584773835704460954623121303564054391855805839779939229) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6f1ac77583560b93
  have hBridge24 : q11EdgeS003G013082F00AtanShifted.hi = N3.frac (25495785498158900203844083978690899855886503608153896370284661231274341912913327979397013994689161666854536212345874744409001479594588116546544614499) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aad26c8aadecf62c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (25495785498158900203844083978690899855886503608153896370284661231274341912913327979397013994689161666854536212345874744409001479594588116546544614499 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (7939764887754653894431855557836901064207315537191151654358473708238445737843340380147272582826236696669182026317871967552694899017792833169481416441692917194262889 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082F00AtanShifted.hi) = N3.frac (7939764887754653894431855557836901064207315537191151654358473708238445737843340380147272582826236696669182026317871967552694899017792833169481416441692917194262889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (25495785497901862934723707998105329212650493234820999261657345023054467095494794489641911686496584773835704460954623121303564054391855805839779939229 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (7939764887759556491297062612262625271968352426181424727002741214677336406184462830827401653259737755564331708086598346594640956648834739983866243405398655416694423 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082F00AtanShifted.lo) = N3.frac (7939764887759556491297062612262625271968352426181424727002741214677336406184462830827401653259737755564331708086598346594640956648834739983866243405398655416694423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G013082F00AtanPositive.lo = N3.frac (7939764887754653894431855557836901064207315537191151654358473708238445737843340380147272582826236696669182026317871967552694899017792833169481416441692917194262889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6a13c4711b42fddf
  have hBridge46 : q11EdgeS003G013082F00AtanPositive.hi = N3.frac (7939764887759556491297062612262625271968352426181424727002741214677336406184462830827401653259737755564331708086598346594640956648834739983866243405398655416694423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3c2914190638a19e
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (7939764887754653894431855557836901064207315537191151654358473708238445737843340380147272582826236696669182026317871967552694899017792833169481416441692917194262889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (7939764887754653894431855557836901064207315537191151654358473708238445737843340380147272582826236696669182026317871967552694899017792833169481416441692917194262889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082F00AtanShifted.hi) = q11EdgeS003G013082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (7939764887759556491297062612262625271968352426181424727002741214677336406184462830827401653259737755564331708086598346594640956648834739983866243405398655416694423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (7939764887759556491297062612262625271968352426181424727002741214677336406184462830827401653259737755564331708086598346594640956648834739983866243405398655416694423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082F00AtanShifted.lo) = q11EdgeS003G013082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G013082F00AtanValue_exact : atanI q11EdgeS003G013082F00AtanArgument = q11EdgeS003G013082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G013082F00AtanArgument q11EdgeS003G013082F00AtanMagnitude q11EdgeS003G013082F00AtanPositive q11EdgeS003G013082F00AtanValue
    q11EdgeS003G013082F00AtanMagnitude_exact q11EdgeS003G013082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F00AtanArgument = N3.frac (3638838971169049897989) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (0 : Int) * 330787242475000000000 ≤ (3638838971169049897989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3638838971169049897989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G013082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082F00AtanPositive.lo = N3.frac (7939764887754653894431855557836901064207315537191151654358473708238445737843340380147272582826236696669182026317871967552694899017792833169481416441692917194262889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6a13c4711b42fddf
  have hBridge10 : q11EdgeS003G013082F00AtanPositive.hi = N3.frac (7939764887759556491297062612262625271968352426181424727002741214677336406184462830827401653259737755564331708086598346594640956648834739983866243405398655416694423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3c2914190638a19e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1627432110975 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (7939764887754653894431855557836901064207315537191151654358473708238445737843340380147272582826236696669182026317871967552694899017792833169481416441692917194262889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1882370248482540177112569687000888438657185421909178331102981896972135646874287682755068398295776748786762379583997434980511755114224913497029177393967892858404864 rfl
  have hInt13 : (7939764887754653894431855557836901064207315537191151654358473708238445737843340380147272582826236696669182026317871967552694899017792833169481416441692917194262889 : Int) * 1099511627776 < ((1627432110975 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3481825134550596956012126938366588072056224129190355722335232414487400713871574986553372321785361703395793929633980520964520519684112672395527622606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS003G013082F00AtanPositive.lo) = N3.frac (1627432110975) 1099511627776 := root129_rdn_cert (1627432110975 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1627432110977 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (7939764887759556491297062612262625271968352426181424727002741214677336406184462830827401653259737755564331708086598346594640956648834739983866243405398655416694423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1908637125042726314894121624619094171221935004649306877474007404956694672375417543563130906640309009304937861126500687728272868671055114544664283411404597911093247 rfl
  have hInt17 : (7939764887759556491297062612262625271968352426181424727002741214677336406184462830827401653259737755564331708086598346594640956648834739983866243405398655416694423 : Int) * 1099511627776 ≤ (1627432110977 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3455558257990410818230575000748382339491474546450227175964206906502841688370445125745309813440829442877618448091477268216759406127282471347892516588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS003G013082F00AtanPositive.hi) = N3.frac (1627432110977) 1099511627776 := root129_rup_cert (1627432110977 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G013082F00AtanValue.lo = N3.frac (1627432110975) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G013082F00AtanValue.hi = N3.frac (1627432110977) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1627432110975 : Int) * 1099511627776 = (1627432110975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G013082F00AtanPositive.lo) = q11EdgeS003G013082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1627432110977 : Int) * 1099511627776 = (1627432110977 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G013082F00AtanPositive.hi) = q11EdgeS003G013082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G013082F00 : EV := ⟨⟨((612518029683 : Rat) / 1099511627776), ((612518029687 : Rat) / 1099511627776)⟩, ⟨((145598771119 : Rat) / 137438953472), ((1164790168953 : Rat) / 1099511627776)⟩, ⟨((1627432110975 : Rat) / 1099511627776), ((1627432110977 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G013082F00AtU_exact : edge q11EdgeS003G013082F00U q11EdgeS003G013082Y = q11EdgeS003G013082F00 := by
  refine q11Edge082_exact q11EdgeS003G013082F00U q11EdgeS003G013082Y q11EdgeS003G013082F00LogArgument q11EdgeS003G013082F00AtanArgument q11EdgeS003G013082F00LogValue q11EdgeS003G013082F00AtanValue q11EdgeS003G013082F00
    q11EdgeS003G013082F00LogArgument_exact q11EdgeS003G013082F00AtanArgument_exact q11EdgeS003G013082F00LogValue_exact q11EdgeS003G013082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F00U = N3.frac (3638838971169049897989) (1266692313233418805000) := rfl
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
  have hInt18 : (0 : Int) * 1266692313233418805000 ≤ (3638838971169049897989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3638838971169049897989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G013082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (253338462646683761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253338462646683760 rfl
  have hInt22 : (0 : Int) * 253338462646683761 ≤ (66157448495000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66157448495000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G013082F00LogValue.lo = N3.frac (145598771119) (68719476736) := rfl
  have hBridge25 : q11EdgeS003G013082F00LogValue.hi = N3.frac (1164790168953) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (145598771119 : Int) * (137438953472 : Int) = (145598771119 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F00LogValue.lo) = N3.frac (145598771119) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1164790168953 : Int) * (1099511627776 : Int) = (1164790168953 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F00LogValue.hi) = N3.frac (1164790168953) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G013082F00AtanValue.lo = N3.frac (1627432110975) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G013082F00AtanValue.hi = N3.frac (1627432110977) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((145598771119 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (8159817647 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F00LogValue.lo) - (1 : Rat)) = N3.frac (8159817647) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (174092865901827897015884840960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3638838971169049897989 : Int) * (8159817647 : Int) * (174092865901827897015884840960000 : Int) = (29692262451536537577834192011883 : Int) * 1266692313233418805000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS003G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F00LogValue.lo) - (1 : Rat))) = N3.frac (29692262451536537577834192011883) (174092865901827897015884840960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (66157448495000000 : Int) * (1627432110975 : Int) * (4352321647545697425397121024 : Int) = (1682293063452151355197265625 : Int) * 253338462646683761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G013082Y * q11EdgeS003G013082F00AtanValue.lo) = N3.frac (1682293063452151355197265625) (4352321647545697425397121024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (174092865901827897015884840960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (174092865901827897015884840960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((29692262451536537577834192011883 : Int) * 4352321647545697425397121024 + (1682293063452151355197265625 : Int) * 174092865901827897015884840960000) * (174092865901827897015884840960000 : Int) = (96983984989622591785724817011883 : Int) * 174092865901827897015884840960000 * 4352321647545697425397121024 := rfl
  have hBridge57 : ((q11EdgeS003G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F00AtanValue.lo)) = N3.frac (96983984989622591785724817011883) (174092865901827897015884840960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1164790168953 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (65278541177 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F00LogValue.hi) - (1 : Rat)) = N3.frac (65278541177) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3638838971169049897989 : Int) * (65278541177 : Int) * (1392742927214623176127078727680000 : Int) = (237538099615931139593842585993053 : Int) * 1266692313233418805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F00LogValue.hi) - (1 : Rat))) = N3.frac (237538099615931139593842585993053) (1392742927214623176127078727680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (66157448495000000 : Int) * (1627432110977 : Int) * (4352321647545697425397121024 : Int) = (1682293063454218775462734375 : Int) * 253338462646683761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G013082Y * q11EdgeS003G013082F00AtanValue.hi) = N3.frac (1682293063454218775462734375) (4352321647545697425397121024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((237538099615931139593842585993053 : Int) * 4352321647545697425397121024 + (1682293063454218775462734375 : Int) * 1392742927214623176127078727680000) * (1392742927214623176127078727680000 : Int) = (775871879921281147741917585993053 : Int) * 1392742927214623176127078727680000 * 4352321647545697425397121024 := rfl
  have hBridge77 : ((q11EdgeS003G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F00AtanValue.hi)) = N3.frac (775871879921281147741917585993053) (1392742927214623176127078727680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (174092865901827897015884840960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (612518029683 : Int) * 174092865901827897015884840960000 ≤ (96983984989622591785724817011883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88727973893042015088199449182208 rfl
  have hInt80 : (96983984989622591785724817011883 : Int) * 1099511627776 < ((612518029683 : Int)+1) * 174092865901827897015884840960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85364892008785881927685391777791 rfl
  have hBridge81 : (rdn ((q11EdgeS003G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F00AtanValue.lo))) = N3.frac (612518029683) 1099511627776 := root129_rdn_cert (612518029683 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1392742927214623176127078727680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((612518029687 : Int)-1) * 1392742927214623176127078727680000 < (775871879921281147741917585993053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1259949608747737093304811549360127 rfl
  have hInt84 : (775871879921281147741917585993053 : Int) * 1099511627776 ≤ (612518029687 : Int) * 1392742927214623176127078727680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132793318466886082822267178319872 rfl
  have hBridge85 : (rup ((q11EdgeS003G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F00AtanValue.hi))) = N3.frac (612518029687) 1099511627776 := root129_rup_cert (612518029687 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G013082F00.g.lo = N3.frac (612518029683) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (612518029683 : Int) * 1099511627776 = (612518029683 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F00AtanValue.lo))) = q11EdgeS003G013082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G013082F00.g.hi = N3.frac (612518029687) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (612518029687 : Int) * 1099511627776 = (612518029687 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F00AtanValue.hi))) = q11EdgeS003G013082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G013082F00.l.lo = N3.frac (145598771119) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (145598771119 : Int) * 137438953472 = (145598771119 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F00LogValue.lo) = q11EdgeS003G013082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G013082F00.l.hi = N3.frac (1164790168953) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1164790168953 : Int) * 1099511627776 = (1164790168953 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F00LogValue.hi) = q11EdgeS003G013082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G013082F00.a.lo = N3.frac (1627432110975) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1627432110975 : Int) * 1099511627776 = (1627432110975 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G013082F00AtanValue.lo = q11EdgeS003G013082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G013082F00.a.hi = N3.frac (1627432110977) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1627432110977 : Int) * 1099511627776 = (1627432110977 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G013082F00AtanValue.hi = q11EdgeS003G013082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G013082F00_exact : edge (q11EdgeS003G013082X + frequencyEdge 0) q11EdgeS003G013082Y = q11EdgeS003G013082F00 := by
  rw [q11EdgeS003G013082F00U_exact]
  exact q11EdgeS003G013082F00AtU_exact

end Li2Lean.P0.Q11Data
end
