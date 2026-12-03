/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G001.Coordinates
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
def q11EdgeS001G001082F01U : Rat := ((781553696259123491509 : Rat) / 200202768009426205000)
def q11EdgeS001G001082F01LogArgument : Rat := ((611038847279944653413812118379814795097081 : Rat) / 40081148318636128665559733340702025000000)
def q11EdgeS001G001082F01AtanArgument : Rat := ((781553696259123491509 : Rat) / 14583111590000000000)
theorem q11EdgeS001G001082F01U_exact : q11EdgeS001G001082X + frequencyEdge 1 = q11EdgeS001G001082F01U := by
  have hBridge1 : q11EdgeS001G001082X = N3.frac (481249544244984184009) (200202768009426205000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481249544244984184009 : Int) * 2 + (3 : Int) * 200202768009426205000) * (200202768009426205000 : Int) = (781553696259123491509 : Int) * 200202768009426205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G001082X + frequencyEdge 1) = N3.frac (781553696259123491509) (200202768009426205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G001082F01U = N3.frac (781553696259123491509) (200202768009426205000) := rfl
  have hInt9 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (781553696259123491509 : Int) * 200202768009426205000 = (781553696259123491509 : Int) * 200202768009426205000 := rfl
  have hBridge12 : (q11EdgeS001G001082X + frequencyEdge 1) = q11EdgeS001G001082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G001082F01LogArgument_exact : q11EdgeS001G001082F01U ^ 2 + q11EdgeS001G001082Y ^ 2 = q11EdgeS001G001082F01LogArgument := by
  have hBridge1 : q11EdgeS001G001082F01U = N3.frac (781553696259123491509) (200202768009426205000) := rfl
  have hInt2 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (781553696259123491509 : Int) * (781553696259123491509 : Int) * (40081148318636128665559733340702025000000 : Int) = (610826180136298261085712118379814795097081 : Int) * 200202768009426205000 * 200202768009426205000 := rfl
  have hBridge6 : (q11EdgeS001G001082F01U * q11EdgeS001G001082F01U) = N3.frac (610826180136298261085712118379814795097081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F01U ^ 2) = (q11EdgeS001G001082F01U * q11EdgeS001G001082F01U) := pow_two q11EdgeS001G001082F01U
  have hBridge8 : (q11EdgeS001G001082F01U ^ 2) = N3.frac (610826180136298261085712118379814795097081) (40081148318636128665559733340702025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt10 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1603245932745445146622389333628081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2916622318000000 : Int) * (2916622318000000 : Int) * (1603245932745445146622389333628081 : Int) = (8506685745855693124000000000000 : Int) * 40040553601885241 * 40040553601885241 := rfl
  have hBridge14 : (q11EdgeS001G001082Y * q11EdgeS001G001082Y) = N3.frac (8506685745855693124000000000000) (1603245932745445146622389333628081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G001082Y ^ 2) = (q11EdgeS001G001082Y * q11EdgeS001G001082Y) := pow_two q11EdgeS001G001082Y
  have hBridge16 : (q11EdgeS001G001082Y ^ 2) = N3.frac (8506685745855693124000000000000) (1603245932745445146622389333628081) := hBridge15.trans hBridge14
  have hInt17 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1603245932745445146622389333628081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((610826180136298261085712118379814795097081 : Int) * 1603245932745445146622389333628081 + (8506685745855693124000000000000 : Int) * 40081148318636128665559733340702025000000) * (40081148318636128665559733340702025000000 : Int) = (611038847279944653413812118379814795097081 : Int) * 40081148318636128665559733340702025000000 * 1603245932745445146622389333628081 := rfl
  have hBridge21 : ((q11EdgeS001G001082F01U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = N3.frac (611038847279944653413812118379814795097081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G001082F01LogArgument = N3.frac (611038847279944653413812118379814795097081) (40081148318636128665559733340702025000000) := rfl
  have hInt23 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (611038847279944653413812118379814795097081 : Int) * 40081148318636128665559733340702025000000 = (611038847279944653413812118379814795097081 : Int) * 40081148318636128665559733340702025000000 := rfl
  have hBridge26 : ((q11EdgeS001G001082F01U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = q11EdgeS001G001082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G001082F01AtanArgument_exact : q11EdgeS001G001082F01U / q11EdgeS001G001082Y = q11EdgeS001G001082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G001082F01U = N3.frac (781553696259123491509) (200202768009426205000) := rfl
  have hBridge2 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2916622318000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (781553696259123491509 : Int) * 40040553601885241 * (14583111590000000000 : Int) = (781553696259123491509 : Int) * 200202768009426205000 * (2916622318000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G001082F01U / q11EdgeS001G001082Y) = N3.frac (781553696259123491509) (14583111590000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G001082F01AtanArgument = N3.frac (781553696259123491509) (14583111590000000000) := rfl
  have hInt10 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781553696259123491509 : Int) * 14583111590000000000 = (781553696259123491509 : Int) * 14583111590000000000 := rfl
  have hBridge13 : (q11EdgeS001G001082F01U / q11EdgeS001G001082Y) = q11EdgeS001G001082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G001082F01LogK : Int := 4
def q11EdgeS001G001082F01LogDown : Rat := ((523815704039 : Rat) / 549755813888)
def q11EdgeS001G001082F01LogUp : Rat := ((1047631408079 : Rat) / 1099511627776)
def q11EdgeS001G001082F01LogY : Rat := ((-25940109849 : Rat) / 1073571517927)
theorem q11EdgeS001G001082F01LogK_exact : logRed q11EdgeS001G001082F01LogArgument = q11EdgeS001G001082F01LogK := by
  have hBridge1 : q11EdgeS001G001082F01LogArgument = N3.frac (611038847279944653413812118379814795097081) (40081148318636128665559733340702025000000) := rfl
  have hInt2 : (40081148318636128665559733340702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1488247286977488968786306023484049322679 : Int) * 611038847279944653413812118379814795097081 + (22688394540817235156701079673230958392804 : Int) * 40081148318636128665559733340702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G001082F01LogArgument.num = (611038847279944653413812118379814795097081 : Int) ∧ q11EdgeS001G001082F01LogArgument.den = (40081148318636128665559733340702025000000 : Nat) := N3.canonical hInt2 (-1488247286977488968786306023484049322679) (22688394540817235156701079673230958392804) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 611038847279944653413812118379814795097081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (611038847279944653413812118379814795097081 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 611038847279944653413812118379814795097081 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40081148318636128665559733340702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40081148318636128665559733340702025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40081148318636128665559733340702025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (641298373098178058648955733451232400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (611038847279944653413812118379814795097081 : Int) * 1 * (641298373098178058648955733451232400000000 : Int) = (611038847279944653413812118379814795097081 : Int) * 40081148318636128665559733340702025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G001082F01LogArgument / pow2z (4 : Int)) = N3.frac (611038847279944653413812118379814795097081) (641298373098178058648955733451232400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (641298373098178058648955733451232400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641298373098178058648955733451232399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (611038847279944653413812118379814795097081 : Int) * 3 ≤ (4 : Int) * 641298373098178058648955733451232400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 732076950552878274354386578665485214708757 rfl
  have hBridge42 : (q11EdgeS001G001082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (641298373098178058648955733451232400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641298373098178058648955733451232399999999 rfl
  have hInt45 : (2 : Int) * 641298373098178058648955733451232400000000 ≤ (611038847279944653413812118379814795097081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 550519795643477842943524888236979585291243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G001082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 134 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G001082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G001082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 611038847279944653413812118379814795097081 : Int) - (Nat.log2 40081148318636128665559733340702025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G001082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G001082F01LogDown_exact : rdn (q11EdgeS001G001082F01LogArgument / pow2z q11EdgeS001G001082F01LogK) = q11EdgeS001G001082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G001082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G001082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F01LogArgument = N3.frac (611038847279944653413812118379814795097081) (40081148318636128665559733340702025000000) := rfl
  have hInt10 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (641298373098178058648955733451232400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (611038847279944653413812118379814795097081 : Int) * 1 * (641298373098178058648955733451232400000000 : Int) = (611038847279944653413812118379814795097081 : Int) * 40081148318636128665559733340702025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F01LogArgument / pow2z q11EdgeS001G001082F01LogK) = N3.frac (611038847279944653413812118379814795097081) (641298373098178058648955733451232400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (641298373098178058648955733451232400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1047631408078 : Int) * 641298373098178058648955733451232400000000 ≤ (611038847279944653413812118379814795097081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167740915438756261419127422184107056121856 rfl
  have hInt18 : (611038847279944653413812118379814795097081 : Int) * 1099511627776 < ((1047631408078 : Int)+1) * 641298373098178058648955733451232400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473557457659421797229828311267125343878143 rfl
  have hBridge19 : (rdn (q11EdgeS001G001082F01LogArgument / pow2z q11EdgeS001G001082F01LogK)) = N3.frac (1047631408078) 1099511627776 := root129_rdn_cert (1047631408078 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082F01LogDown = N3.frac (523815704039) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047631408078 : Int) * 549755813888 = (523815704039 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G001082F01LogArgument / pow2z q11EdgeS001G001082F01LogK)) = q11EdgeS001G001082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082F01LogUp_exact : rup (q11EdgeS001G001082F01LogArgument / pow2z q11EdgeS001G001082F01LogK) = q11EdgeS001G001082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G001082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G001082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F01LogArgument = N3.frac (611038847279944653413812118379814795097081) (40081148318636128665559733340702025000000) := rfl
  have hInt10 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (641298373098178058648955733451232400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (611038847279944653413812118379814795097081 : Int) * 1 * (641298373098178058648955733451232400000000 : Int) = (611038847279944653413812118379814795097081 : Int) * 40081148318636128665559733340702025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F01LogArgument / pow2z q11EdgeS001G001082F01LogK) = N3.frac (611038847279944653413812118379814795097081) (641298373098178058648955733451232400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (641298373098178058648955733451232400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1047631408079 : Int)-1) * 641298373098178058648955733451232400000000 < (611038847279944653413812118379814795097081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167740915438756261419127422184107056121855 rfl
  have hInt18 : (611038847279944653413812118379814795097081 : Int) * 1099511627776 ≤ (1047631408079 : Int) * 641298373098178058648955733451232400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 473557457659421797229828311267125343878144 rfl
  have hBridge19 : (rup (q11EdgeS001G001082F01LogArgument / pow2z q11EdgeS001G001082F01LogK)) = N3.frac (1047631408079) 1099511627776 := root129_rup_cert (1047631408079 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082F01LogUp = N3.frac (1047631408079) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047631408079 : Int) * 1099511627776 = (1047631408079 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G001082F01LogArgument / pow2z q11EdgeS001G001082F01LogK)) = q11EdgeS001G001082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082F01LogY_exact : logCoordinate q11EdgeS001G001082F01LogDown = q11EdgeS001G001082F01LogY := by
  have hBridge1 : q11EdgeS001G001082F01LogDown = N3.frac (523815704039) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((523815704039 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-25940109849 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G001082F01LogDown - (1 : Rat)) = N3.frac (-25940109849) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((523815704039 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1073571517927 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G001082F01LogDown + (1 : Rat)) = N3.frac (1073571517927) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25940109849 : Int) * 549755813888 * (1073571517927 : Int) = (-25940109849 : Int) * 549755813888 * (1073571517927 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G001082F01LogDown - (1 : Rat)) / (q11EdgeS001G001082F01LogDown + (1 : Rat))) = N3.frac (-25940109849) (1073571517927) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G001082F01LogDown = ((q11EdgeS001G001082F01LogDown - (1 : Rat)) / (q11EdgeS001G001082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G001082F01LogDown = N3.frac (-25940109849) (1073571517927) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G001082F01LogY = N3.frac (-25940109849) (1073571517927) := rfl
  have hInt23 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25940109849 : Int) * 1073571517927 = (-25940109849 : Int) * 1073571517927 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G001082F01LogDown = q11EdgeS001G001082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G001082F01LogH0 : Rat := ((783168260689664309969800802700052209925218049406113758300608563227873645442242400430117269161066003831867194212941813971788 : Rat) / 783015826245111182918700220095383673217761043169449529892532968846613151849837435221644552398710182589186338040420723794865)
def q11EdgeS001G001082F01LogH1 : Rat := ((679611541384024378537001949206003302791855873325649786626822113457304246710027936732838834196137569 : Rat) / 2038120384601525206925931690985042129826688761975878871205409135464539520160334726775667414144623555)
def q11EdgeS001G001082F01LogH2 : Rat := ((117939087724225487476861058795324077338660102605508295483354361573538693728 : Rat) / 589449516556761993402643373295692346094378554726209996597086205319095181265)
def q11EdgeS001G001082F01LogH3 : Rat := ((14618872063436757976475897674407404888631950545495 : Rat) / 102285635881198698880714297946103377585418454416557)
def q11EdgeS001G001082F01LogH4 : Rat := ((12684169848835715387375828 : Rat) / 114103024606304205355355571)
def q11EdgeS001G001082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082F01LogP1 : Rat := ((672889298978186802801 : Rat) / 1152555804104082882377329)
def q11EdgeS001G001082F01LogP2 : Rat := ((452780008679355667056108068570042461445601 : Rat) / 1328384881574009076372912960339004903706733174241)
def q11EdgeS001G001082F01LogP3 : Rat := ((304670822631588970959974235202586731185191633368382750775928401 : Rat) / 1531037705342238943902969800768032067777606635652493497654769364465182289)
def q11EdgeS001G001082F01LogP4 : Rat := ((205009736259677393190544017833266306205471805275672689846036726268695502526682251201 : Rat) / 1764606393594394118550590208645058121062068192186908113597756827242025558580376386818759665926081)
def q11EdgeS001G001082F01LogP5 : Rat := ((137948857715477285265385213938682467219832462376669624122631293726207038280936510349283875394339332414001 : Rat) / 2033807340896392682905714857390606943422755956284284493227358360640553641168408922653622214022623850881003475429664217649)
def q11EdgeS001G001082F01LogP6 : Rat := ((92824310163009146295923586914266049630800260354371038544906818543030388148907287872112062003452508413777442929030383478416801 : Rat) / 2344076455179628479586780747628210219000160854916014078323889993736000979869233137160360677287843964792395188947206603626287985241582953999279521)
theorem q11EdgeS001G001082F01LogH6_exact : hsum (q11EdgeS001G001082F01LogY ^ 2) 6 0 = q11EdgeS001G001082F01LogH6 := by
  have hBridge1 : q11EdgeS001G001082F01LogY = N3.frac (-25940109849) (1073571517927) := rfl
  have hInt2 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25940109849 : Int) * (-25940109849 : Int) * (1152555804104082882377329 : Int) = (672889298978186802801 : Int) * 1073571517927 * 1073571517927 := rfl
  have hBridge6 : (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) = N3.frac (672889298978186802801) (1152555804104082882377329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F01LogY ^ 2) = (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) := pow_two q11EdgeS001G001082F01LogY
  have hBridge8 : (q11EdgeS001G001082F01LogY ^ 2) = N3.frac (672889298978186802801) (1152555804104082882377329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G001082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G001082F01LogH5_exact : hsum (q11EdgeS001G001082F01LogY ^ 2) 5 1 = q11EdgeS001G001082F01LogH5 := by
  have hBridge1 : q11EdgeS001G001082F01LogY = N3.frac (-25940109849) (1073571517927) := rfl
  have hInt2 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25940109849 : Int) * (-25940109849 : Int) * (1152555804104082882377329 : Int) = (672889298978186802801 : Int) * 1073571517927 * 1073571517927 := rfl
  have hBridge6 : (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) = N3.frac (672889298978186802801) (1152555804104082882377329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F01LogY ^ 2) = (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) := pow_two q11EdgeS001G001082F01LogY
  have hBridge8 : (q11EdgeS001G001082F01LogY ^ 2) = N3.frac (672889298978186802801) (1152555804104082882377329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (672889298978186802801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1152555804104082882377329 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G001082F01LogY ^ 2) * q11EdgeS001G001082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082F01LogY ^ 2) * q11EdgeS001G001082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082F01LogY ^ 2) * q11EdgeS001G001082F01LogH6)) = q11EdgeS001G001082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F01LogY ^ 2) 5 0 q11EdgeS001G001082F01LogH6 q11EdgeS001G001082F01LogH5 q11EdgeS001G001082F01LogH6_exact hBridge32
theorem q11EdgeS001G001082F01LogH4_exact : hsum (q11EdgeS001G001082F01LogY ^ 2) 4 2 = q11EdgeS001G001082F01LogH4 := by
  have hBridge1 : q11EdgeS001G001082F01LogY = N3.frac (-25940109849) (1073571517927) := rfl
  have hInt2 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25940109849 : Int) * (-25940109849 : Int) * (1152555804104082882377329 : Int) = (672889298978186802801 : Int) * 1073571517927 * 1073571517927 := rfl
  have hBridge6 : (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) = N3.frac (672889298978186802801) (1152555804104082882377329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F01LogY ^ 2) = (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) := pow_two q11EdgeS001G001082F01LogY
  have hBridge8 : (q11EdgeS001G001082F01LogY ^ 2) = N3.frac (672889298978186802801) (1152555804104082882377329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F01LogH4 = N3.frac (12684169848835715387375828) (114103024606304205355355571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12678113845144911706150619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (672889298978186802801 : Int) * (1 : Int) * (12678113845144911706150619 : Int) = (672889298978186802801 : Int) * 1152555804104082882377329 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G001082F01LogY ^ 2) * q11EdgeS001G001082F01LogH5) = N3.frac (672889298978186802801) (12678113845144911706150619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12678113845144911706150619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114103024606304205355355571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12678113845144911706150619 + (672889298978186802801 : Int) * 9) * (114103024606304205355355571 : Int) = (12684169848835715387375828 : Int) * 9 * 12678113845144911706150619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082F01LogY ^ 2) * q11EdgeS001G001082F01LogH5)) = N3.frac (12684169848835715387375828) (114103024606304205355355571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114103024606304205355355571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114103024606304205355355571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12684169848835715387375828 : Int) * 114103024606304205355355571 = (12684169848835715387375828 : Int) * 114103024606304205355355571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082F01LogY ^ 2) * q11EdgeS001G001082F01LogH5)) = q11EdgeS001G001082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F01LogY ^ 2) 4 1 q11EdgeS001G001082F01LogH5 q11EdgeS001G001082F01LogH4 q11EdgeS001G001082F01LogH5_exact hBridge32
theorem q11EdgeS001G001082F01LogH3_exact : hsum (q11EdgeS001G001082F01LogY ^ 2) 3 3 = q11EdgeS001G001082F01LogH3 := by
  have hBridge1 : q11EdgeS001G001082F01LogY = N3.frac (-25940109849) (1073571517927) := rfl
  have hInt2 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25940109849 : Int) * (-25940109849 : Int) * (1152555804104082882377329 : Int) = (672889298978186802801 : Int) * 1073571517927 * 1073571517927 := rfl
  have hBridge6 : (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) = N3.frac (672889298978186802801) (1152555804104082882377329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F01LogY ^ 2) = (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) := pow_two q11EdgeS001G001082F01LogY
  have hBridge8 : (q11EdgeS001G001082F01LogY ^ 2) = N3.frac (672889298978186802801) (1152555804104082882377329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F01LogH3 = N3.frac (14618872063436757976475897674407404888631950545495) (102285635881198698880714297946103377585418454416557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F01LogH4 = N3.frac (12684169848835715387375828) (114103024606304205355355571) := rfl
  have hInt19 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114103024606304205355355571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14612233697314099840102042563729053940774064916651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (672889298978186802801 : Int) * (12684169848835715387375828 : Int) * (14612233697314099840102042563729053940774064916651 : Int) = (948338017522590910550730096907278265412232692 : Int) * 1152555804104082882377329 * 114103024606304205355355571 := rfl
  have hBridge23 : ((q11EdgeS001G001082F01LogY ^ 2) * q11EdgeS001G001082F01LogH4) = N3.frac (948338017522590910550730096907278265412232692) (14612233697314099840102042563729053940774064916651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14612233697314099840102042563729053940774064916651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (102285635881198698880714297946103377585418454416557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14612233697314099840102042563729053940774064916651 + (948338017522590910550730096907278265412232692 : Int) * 7) * (102285635881198698880714297946103377585418454416557 : Int) = (14618872063436757976475897674407404888631950545495 : Int) * 7 * 14612233697314099840102042563729053940774064916651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082F01LogY ^ 2) * q11EdgeS001G001082F01LogH4)) = N3.frac (14618872063436757976475897674407404888631950545495) (102285635881198698880714297946103377585418454416557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102285635881198698880714297946103377585418454416557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (102285635881198698880714297946103377585418454416557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14618872063436757976475897674407404888631950545495 : Int) * 102285635881198698880714297946103377585418454416557 = (14618872063436757976475897674407404888631950545495 : Int) * 102285635881198698880714297946103377585418454416557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082F01LogY ^ 2) * q11EdgeS001G001082F01LogH4)) = q11EdgeS001G001082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F01LogY ^ 2) 3 2 q11EdgeS001G001082F01LogH4 q11EdgeS001G001082F01LogH3 q11EdgeS001G001082F01LogH4_exact hBridge32
theorem q11EdgeS001G001082F01LogH2_exact : hsum (q11EdgeS001G001082F01LogY ^ 2) 2 4 = q11EdgeS001G001082F01LogH2 := by
  have hBridge1 : q11EdgeS001G001082F01LogY = N3.frac (-25940109849) (1073571517927) := rfl
  have hInt2 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25940109849 : Int) * (-25940109849 : Int) * (1152555804104082882377329 : Int) = (672889298978186802801 : Int) * 1073571517927 * 1073571517927 := rfl
  have hBridge6 : (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) = N3.frac (672889298978186802801) (1152555804104082882377329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F01LogY ^ 2) = (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) := pow_two q11EdgeS001G001082F01LogY
  have hBridge8 : (q11EdgeS001G001082F01LogY ^ 2) = N3.frac (672889298978186802801) (1152555804104082882377329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F01LogH2 = N3.frac (117939087724225487476861058795324077338660102605508295483354361573538693728) (589449516556761993402643373295692346094378554726209996597086205319095181265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F01LogH3 = N3.frac (14618872063436757976475897674407404888631950545495) (102285635881198698880714297946103377585418454416557) := rfl
  have hInt19 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102285635881198698880714297946103377585418454416557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117889903311352398680528674659138469218875710945241999319417241063819036253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (672889298978186802801 : Int) * (14618872063436757976475897674407404888631950545495 : Int) * (117889903311352398680528674659138469218875710945241999319417241063819036253 : Int) = (9836882574617759266476827237121623956878332053259232787424101943931495 : Int) * 1152555804104082882377329 * 102285635881198698880714297946103377585418454416557 := rfl
  have hBridge23 : ((q11EdgeS001G001082F01LogY ^ 2) * q11EdgeS001G001082F01LogH3) = N3.frac (9836882574617759266476827237121623956878332053259232787424101943931495) (117889903311352398680528674659138469218875710945241999319417241063819036253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117889903311352398680528674659138469218875710945241999319417241063819036253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (589449516556761993402643373295692346094378554726209996597086205319095181265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 117889903311352398680528674659138469218875710945241999319417241063819036253 + (9836882574617759266476827237121623956878332053259232787424101943931495 : Int) * 5) * (589449516556761993402643373295692346094378554726209996597086205319095181265 : Int) = (117939087724225487476861058795324077338660102605508295483354361573538693728 : Int) * 5 * 117889903311352398680528674659138469218875710945241999319417241063819036253 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082F01LogY ^ 2) * q11EdgeS001G001082F01LogH3)) = N3.frac (117939087724225487476861058795324077338660102605508295483354361573538693728) (589449516556761993402643373295692346094378554726209996597086205319095181265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (589449516556761993402643373295692346094378554726209996597086205319095181265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (589449516556761993402643373295692346094378554726209996597086205319095181265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117939087724225487476861058795324077338660102605508295483354361573538693728 : Int) * 589449516556761993402643373295692346094378554726209996597086205319095181265 = (117939087724225487476861058795324077338660102605508295483354361573538693728 : Int) * 589449516556761993402643373295692346094378554726209996597086205319095181265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082F01LogY ^ 2) * q11EdgeS001G001082F01LogH3)) = q11EdgeS001G001082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F01LogY ^ 2) 2 3 q11EdgeS001G001082F01LogH3 q11EdgeS001G001082F01LogH2 q11EdgeS001G001082F01LogH3_exact hBridge32
theorem q11EdgeS001G001082F01LogH1_exact : hsum (q11EdgeS001G001082F01LogY ^ 2) 1 5 = q11EdgeS001G001082F01LogH1 := by
  have hBridge1 : q11EdgeS001G001082F01LogY = N3.frac (-25940109849) (1073571517927) := rfl
  have hInt2 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25940109849 : Int) * (-25940109849 : Int) * (1152555804104082882377329 : Int) = (672889298978186802801 : Int) * 1073571517927 * 1073571517927 := rfl
  have hBridge6 : (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) = N3.frac (672889298978186802801) (1152555804104082882377329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F01LogY ^ 2) = (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) := pow_two q11EdgeS001G001082F01LogY
  have hBridge8 : (q11EdgeS001G001082F01LogY ^ 2) = N3.frac (672889298978186802801) (1152555804104082882377329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F01LogH1 = N3.frac (679611541384024378537001949206003302791855873325649786626822113457304246710027936732838834196137569) (2038120384601525206925931690985042129826688761975878871205409135464539520160334726775667414144623555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F01LogH2 = N3.frac (117939087724225487476861058795324077338660102605508295483354361573538693728) (589449516556761993402643373295692346094378554726209996597086205319095181265) := rfl
  have hInt19 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (589449516556761993402643373295692346094378554726209996597086205319095181265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (679373461533841735641977230328347376608896253991959623735136378488179840053444908925222471381541185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (672889298978186802801 : Int) * (117939087724225487476861058795324077338660102605508295483354361573538693728 : Int) * (679373461533841735641977230328347376608896253991959623735136378488179840053444908925222471381541185 : Int) = (79359950060880965008239625885308727653206444563387630561911656374802218861009269205454271532128 : Int) * 1152555804104082882377329 * 589449516556761993402643373295692346094378554726209996597086205319095181265 := rfl
  have hBridge23 : ((q11EdgeS001G001082F01LogY ^ 2) * q11EdgeS001G001082F01LogH2) = N3.frac (79359950060880965008239625885308727653206444563387630561911656374802218861009269205454271532128) (679373461533841735641977230328347376608896253991959623735136378488179840053444908925222471381541185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (679373461533841735641977230328347376608896253991959623735136378488179840053444908925222471381541185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2038120384601525206925931690985042129826688761975878871205409135464539520160334726775667414144623555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 679373461533841735641977230328347376608896253991959623735136378488179840053444908925222471381541185 + (79359950060880965008239625885308727653206444563387630561911656374802218861009269205454271532128 : Int) * 3) * (2038120384601525206925931690985042129826688761975878871205409135464539520160334726775667414144623555 : Int) = (679611541384024378537001949206003302791855873325649786626822113457304246710027936732838834196137569 : Int) * 3 * 679373461533841735641977230328347376608896253991959623735136378488179840053444908925222471381541185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082F01LogY ^ 2) * q11EdgeS001G001082F01LogH2)) = N3.frac (679611541384024378537001949206003302791855873325649786626822113457304246710027936732838834196137569) (2038120384601525206925931690985042129826688761975878871205409135464539520160334726775667414144623555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2038120384601525206925931690985042129826688761975878871205409135464539520160334726775667414144623555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2038120384601525206925931690985042129826688761975878871205409135464539520160334726775667414144623555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (679611541384024378537001949206003302791855873325649786626822113457304246710027936732838834196137569 : Int) * 2038120384601525206925931690985042129826688761975878871205409135464539520160334726775667414144623555 = (679611541384024378537001949206003302791855873325649786626822113457304246710027936732838834196137569 : Int) * 2038120384601525206925931690985042129826688761975878871205409135464539520160334726775667414144623555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082F01LogY ^ 2) * q11EdgeS001G001082F01LogH2)) = q11EdgeS001G001082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F01LogY ^ 2) 1 4 q11EdgeS001G001082F01LogH2 q11EdgeS001G001082F01LogH1 q11EdgeS001G001082F01LogH2_exact hBridge32
theorem q11EdgeS001G001082F01LogH0_exact : hsum (q11EdgeS001G001082F01LogY ^ 2) 0 6 = q11EdgeS001G001082F01LogH0 := by
  have hBridge1 : q11EdgeS001G001082F01LogY = N3.frac (-25940109849) (1073571517927) := rfl
  have hInt2 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25940109849 : Int) * (-25940109849 : Int) * (1152555804104082882377329 : Int) = (672889298978186802801 : Int) * 1073571517927 * 1073571517927 := rfl
  have hBridge6 : (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) = N3.frac (672889298978186802801) (1152555804104082882377329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F01LogY ^ 2) = (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) := pow_two q11EdgeS001G001082F01LogY
  have hBridge8 : (q11EdgeS001G001082F01LogY ^ 2) = N3.frac (672889298978186802801) (1152555804104082882377329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F01LogH0 = N3.frac (783168260689664309969800802700052209925218049406113758300608563227873645442242400430117269161066003831867194212941813971788) (783015826245111182918700220095383673217761043169449529892532968846613151849837435221644552398710182589186338040420723794865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F01LogH1 = N3.frac (679611541384024378537001949206003302791855873325649786626822113457304246710027936732838834196137569) (2038120384601525206925931690985042129826688761975878871205409135464539520160334726775667414144623555) := rfl
  have hInt19 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2038120384601525206925931690985042129826688761975878871205409135464539520160334726775667414144623555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (783015826245111182918700220095383673217761043169449529892532968846613151849837435221644552398710182589186338040420723794865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (672889298978186802801 : Int) * (679611541384024378537001949206003302791855873325649786626822113457304246710027936732838834196137569 : Int) * (783015826245111182918700220095383673217761043169449529892532968846613151849837435221644552398710182589186338040420723794865 : Int) = (152434444553127051100582604668536707457006236664228408075594381260493592404965208472716762355821242680856172521090176923 : Int) * 1152555804104082882377329 * 2038120384601525206925931690985042129826688761975878871205409135464539520160334726775667414144623555 := rfl
  have hBridge23 : ((q11EdgeS001G001082F01LogY ^ 2) * q11EdgeS001G001082F01LogH1) = N3.frac (152434444553127051100582604668536707457006236664228408075594381260493592404965208472716762355821242680856172521090176923) (783015826245111182918700220095383673217761043169449529892532968846613151849837435221644552398710182589186338040420723794865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (783015826245111182918700220095383673217761043169449529892532968846613151849837435221644552398710182589186338040420723794865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (783015826245111182918700220095383673217761043169449529892532968846613151849837435221644552398710182589186338040420723794865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 783015826245111182918700220095383673217761043169449529892532968846613151849837435221644552398710182589186338040420723794865 + (152434444553127051100582604668536707457006236664228408075594381260493592404965208472716762355821242680856172521090176923 : Int) * 1) * (783015826245111182918700220095383673217761043169449529892532968846613151849837435221644552398710182589186338040420723794865 : Int) = (783168260689664309969800802700052209925218049406113758300608563227873645442242400430117269161066003831867194212941813971788 : Int) * 1 * 783015826245111182918700220095383673217761043169449529892532968846613151849837435221644552398710182589186338040420723794865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082F01LogY ^ 2) * q11EdgeS001G001082F01LogH1)) = N3.frac (783168260689664309969800802700052209925218049406113758300608563227873645442242400430117269161066003831867194212941813971788) (783015826245111182918700220095383673217761043169449529892532968846613151849837435221644552398710182589186338040420723794865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (783015826245111182918700220095383673217761043169449529892532968846613151849837435221644552398710182589186338040420723794865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (783015826245111182918700220095383673217761043169449529892532968846613151849837435221644552398710182589186338040420723794865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (783168260689664309969800802700052209925218049406113758300608563227873645442242400430117269161066003831867194212941813971788 : Int) * 783015826245111182918700220095383673217761043169449529892532968846613151849837435221644552398710182589186338040420723794865 = (783168260689664309969800802700052209925218049406113758300608563227873645442242400430117269161066003831867194212941813971788 : Int) * 783015826245111182918700220095383673217761043169449529892532968846613151849837435221644552398710182589186338040420723794865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082F01LogY ^ 2) * q11EdgeS001G001082F01LogH1)) = q11EdgeS001G001082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F01LogY ^ 2) 0 5 q11EdgeS001G001082F01LogH1 q11EdgeS001G001082F01LogH0 q11EdgeS001G001082F01LogH1_exact hBridge32
theorem q11EdgeS001G001082F01LogP0_exact : (q11EdgeS001G001082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G001082F01LogP0 := by
  have hBridge1 : q11EdgeS001G001082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G001082F01LogP1_exact : (q11EdgeS001G001082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G001082F01LogP1 := by
  have hBridge1 : q11EdgeS001G001082F01LogP1 = N3.frac (672889298978186802801) (1152555804104082882377329) := rfl
  have hBridge2 : q11EdgeS001G001082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082F01LogY = N3.frac (-25940109849) (1073571517927) := rfl
  have hInt4 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25940109849 : Int) * (-25940109849 : Int) * (1152555804104082882377329 : Int) = (672889298978186802801 : Int) * 1073571517927 * 1073571517927 := rfl
  have hBridge8 : (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) = N3.frac (672889298978186802801) (1152555804104082882377329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F01LogY ^ 2) = (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) := pow_two q11EdgeS001G001082F01LogY
  have hBridge10 : (q11EdgeS001G001082F01LogY ^ 2) = N3.frac (672889298978186802801) (1152555804104082882377329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (672889298978186802801 : Int) * (1152555804104082882377329 : Int) = (672889298978186802801 : Int) * 1 * 1152555804104082882377329 := rfl
  have hBridge15 : (q11EdgeS001G001082F01LogP0 * (q11EdgeS001G001082F01LogY ^ 2)) = N3.frac (672889298978186802801) (1152555804104082882377329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (672889298978186802801 : Int) * 1152555804104082882377329 = (672889298978186802801 : Int) * 1152555804104082882377329 := rfl
  have hBridge19 : (q11EdgeS001G001082F01LogP0 * (q11EdgeS001G001082F01LogY ^ 2)) = q11EdgeS001G001082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F01LogY ^ 2) 0 q11EdgeS001G001082F01LogP0 q11EdgeS001G001082F01LogP1 q11EdgeS001G001082F01LogP0_exact hBridge19
theorem q11EdgeS001G001082F01LogP2_exact : (q11EdgeS001G001082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G001082F01LogP2 := by
  have hBridge1 : q11EdgeS001G001082F01LogP2 = N3.frac (452780008679355667056108068570042461445601) (1328384881574009076372912960339004903706733174241) := rfl
  have hBridge2 : q11EdgeS001G001082F01LogP1 = N3.frac (672889298978186802801) (1152555804104082882377329) := rfl
  have hBridge3 : q11EdgeS001G001082F01LogY = N3.frac (-25940109849) (1073571517927) := rfl
  have hInt4 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25940109849 : Int) * (-25940109849 : Int) * (1152555804104082882377329 : Int) = (672889298978186802801 : Int) * 1073571517927 * 1073571517927 := rfl
  have hBridge8 : (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) = N3.frac (672889298978186802801) (1152555804104082882377329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F01LogY ^ 2) = (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) := pow_two q11EdgeS001G001082F01LogY
  have hBridge10 : (q11EdgeS001G001082F01LogY ^ 2) = N3.frac (672889298978186802801) (1152555804104082882377329) := hBridge9.trans hBridge8
  have hInt11 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1328384881574009076372912960339004903706733174241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (672889298978186802801 : Int) * (672889298978186802801 : Int) * (1328384881574009076372912960339004903706733174241 : Int) = (452780008679355667056108068570042461445601 : Int) * 1152555804104082882377329 * 1152555804104082882377329 := rfl
  have hBridge15 : (q11EdgeS001G001082F01LogP1 * (q11EdgeS001G001082F01LogY ^ 2)) = N3.frac (452780008679355667056108068570042461445601) (1328384881574009076372912960339004903706733174241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1328384881574009076372912960339004903706733174241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1328384881574009076372912960339004903706733174241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (452780008679355667056108068570042461445601 : Int) * 1328384881574009076372912960339004903706733174241 = (452780008679355667056108068570042461445601 : Int) * 1328384881574009076372912960339004903706733174241 := rfl
  have hBridge19 : (q11EdgeS001G001082F01LogP1 * (q11EdgeS001G001082F01LogY ^ 2)) = q11EdgeS001G001082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F01LogY ^ 2) 1 q11EdgeS001G001082F01LogP1 q11EdgeS001G001082F01LogP2 q11EdgeS001G001082F01LogP1_exact hBridge19
theorem q11EdgeS001G001082F01LogP3_exact : (q11EdgeS001G001082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G001082F01LogP3 := by
  have hBridge1 : q11EdgeS001G001082F01LogP3 = N3.frac (304670822631588970959974235202586731185191633368382750775928401) (1531037705342238943902969800768032067777606635652493497654769364465182289) := rfl
  have hBridge2 : q11EdgeS001G001082F01LogP2 = N3.frac (452780008679355667056108068570042461445601) (1328384881574009076372912960339004903706733174241) := rfl
  have hBridge3 : q11EdgeS001G001082F01LogY = N3.frac (-25940109849) (1073571517927) := rfl
  have hInt4 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25940109849 : Int) * (-25940109849 : Int) * (1152555804104082882377329 : Int) = (672889298978186802801 : Int) * 1073571517927 * 1073571517927 := rfl
  have hBridge8 : (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) = N3.frac (672889298978186802801) (1152555804104082882377329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F01LogY ^ 2) = (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) := pow_two q11EdgeS001G001082F01LogY
  have hBridge10 : (q11EdgeS001G001082F01LogY ^ 2) = N3.frac (672889298978186802801) (1152555804104082882377329) := hBridge9.trans hBridge8
  have hInt11 : (1328384881574009076372912960339004903706733174241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1531037705342238943902969800768032067777606635652493497654769364465182289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (452780008679355667056108068570042461445601 : Int) * (672889298978186802801 : Int) * (1531037705342238943902969800768032067777606635652493497654769364465182289 : Int) = (304670822631588970959974235202586731185191633368382750775928401 : Int) * 1328384881574009076372912960339004903706733174241 * 1152555804104082882377329 := rfl
  have hBridge15 : (q11EdgeS001G001082F01LogP2 * (q11EdgeS001G001082F01LogY ^ 2)) = N3.frac (304670822631588970959974235202586731185191633368382750775928401) (1531037705342238943902969800768032067777606635652493497654769364465182289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1531037705342238943902969800768032067777606635652493497654769364465182289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1531037705342238943902969800768032067777606635652493497654769364465182289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (304670822631588970959974235202586731185191633368382750775928401 : Int) * 1531037705342238943902969800768032067777606635652493497654769364465182289 = (304670822631588970959974235202586731185191633368382750775928401 : Int) * 1531037705342238943902969800768032067777606635652493497654769364465182289 := rfl
  have hBridge19 : (q11EdgeS001G001082F01LogP2 * (q11EdgeS001G001082F01LogY ^ 2)) = q11EdgeS001G001082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F01LogY ^ 2) 2 q11EdgeS001G001082F01LogP2 q11EdgeS001G001082F01LogP3 q11EdgeS001G001082F01LogP2_exact hBridge19
theorem q11EdgeS001G001082F01LogP4_exact : (q11EdgeS001G001082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G001082F01LogP4 := by
  have hBridge1 : q11EdgeS001G001082F01LogP4 = N3.frac (205009736259677393190544017833266306205471805275672689846036726268695502526682251201) (1764606393594394118550590208645058121062068192186908113597756827242025558580376386818759665926081) := rfl
  have hBridge2 : q11EdgeS001G001082F01LogP3 = N3.frac (304670822631588970959974235202586731185191633368382750775928401) (1531037705342238943902969800768032067777606635652493497654769364465182289) := rfl
  have hBridge3 : q11EdgeS001G001082F01LogY = N3.frac (-25940109849) (1073571517927) := rfl
  have hInt4 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25940109849 : Int) * (-25940109849 : Int) * (1152555804104082882377329 : Int) = (672889298978186802801 : Int) * 1073571517927 * 1073571517927 := rfl
  have hBridge8 : (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) = N3.frac (672889298978186802801) (1152555804104082882377329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F01LogY ^ 2) = (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) := pow_two q11EdgeS001G001082F01LogY
  have hBridge10 : (q11EdgeS001G001082F01LogY ^ 2) = N3.frac (672889298978186802801) (1152555804104082882377329) := hBridge9.trans hBridge8
  have hInt11 : (1531037705342238943902969800768032067777606635652493497654769364465182289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1764606393594394118550590208645058121062068192186908113597756827242025558580376386818759665926081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (304670822631588970959974235202586731185191633368382750775928401 : Int) * (672889298978186802801 : Int) * (1764606393594394118550590208645058121062068192186908113597756827242025558580376386818759665926081 : Int) = (205009736259677393190544017833266306205471805275672689846036726268695502526682251201 : Int) * 1531037705342238943902969800768032067777606635652493497654769364465182289 * 1152555804104082882377329 := rfl
  have hBridge15 : (q11EdgeS001G001082F01LogP3 * (q11EdgeS001G001082F01LogY ^ 2)) = N3.frac (205009736259677393190544017833266306205471805275672689846036726268695502526682251201) (1764606393594394118550590208645058121062068192186908113597756827242025558580376386818759665926081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1764606393594394118550590208645058121062068192186908113597756827242025558580376386818759665926081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1764606393594394118550590208645058121062068192186908113597756827242025558580376386818759665926081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (205009736259677393190544017833266306205471805275672689846036726268695502526682251201 : Int) * 1764606393594394118550590208645058121062068192186908113597756827242025558580376386818759665926081 = (205009736259677393190544017833266306205471805275672689846036726268695502526682251201 : Int) * 1764606393594394118550590208645058121062068192186908113597756827242025558580376386818759665926081 := rfl
  have hBridge19 : (q11EdgeS001G001082F01LogP3 * (q11EdgeS001G001082F01LogY ^ 2)) = q11EdgeS001G001082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F01LogY ^ 2) 3 q11EdgeS001G001082F01LogP3 q11EdgeS001G001082F01LogP4 q11EdgeS001G001082F01LogP3_exact hBridge19
theorem q11EdgeS001G001082F01LogP5_exact : (q11EdgeS001G001082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G001082F01LogP5 := by
  have hBridge1 : q11EdgeS001G001082F01LogP5 = N3.frac (137948857715477285265385213938682467219832462376669624122631293726207038280936510349283875394339332414001) (2033807340896392682905714857390606943422755956284284493227358360640553641168408922653622214022623850881003475429664217649) := rfl
  have hBridge2 : q11EdgeS001G001082F01LogP4 = N3.frac (205009736259677393190544017833266306205471805275672689846036726268695502526682251201) (1764606393594394118550590208645058121062068192186908113597756827242025558580376386818759665926081) := rfl
  have hBridge3 : q11EdgeS001G001082F01LogY = N3.frac (-25940109849) (1073571517927) := rfl
  have hInt4 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25940109849 : Int) * (-25940109849 : Int) * (1152555804104082882377329 : Int) = (672889298978186802801 : Int) * 1073571517927 * 1073571517927 := rfl
  have hBridge8 : (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) = N3.frac (672889298978186802801) (1152555804104082882377329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F01LogY ^ 2) = (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) := pow_two q11EdgeS001G001082F01LogY
  have hBridge10 : (q11EdgeS001G001082F01LogY ^ 2) = N3.frac (672889298978186802801) (1152555804104082882377329) := hBridge9.trans hBridge8
  have hInt11 : (1764606393594394118550590208645058121062068192186908113597756827242025558580376386818759665926081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2033807340896392682905714857390606943422755956284284493227358360640553641168408922653622214022623850881003475429664217649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (205009736259677393190544017833266306205471805275672689846036726268695502526682251201 : Int) * (672889298978186802801 : Int) * (2033807340896392682905714857390606943422755956284284493227358360640553641168408922653622214022623850881003475429664217649 : Int) = (137948857715477285265385213938682467219832462376669624122631293726207038280936510349283875394339332414001 : Int) * 1764606393594394118550590208645058121062068192186908113597756827242025558580376386818759665926081 * 1152555804104082882377329 := rfl
  have hBridge15 : (q11EdgeS001G001082F01LogP4 * (q11EdgeS001G001082F01LogY ^ 2)) = N3.frac (137948857715477285265385213938682467219832462376669624122631293726207038280936510349283875394339332414001) (2033807340896392682905714857390606943422755956284284493227358360640553641168408922653622214022623850881003475429664217649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2033807340896392682905714857390606943422755956284284493227358360640553641168408922653622214022623850881003475429664217649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2033807340896392682905714857390606943422755956284284493227358360640553641168408922653622214022623850881003475429664217649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137948857715477285265385213938682467219832462376669624122631293726207038280936510349283875394339332414001 : Int) * 2033807340896392682905714857390606943422755956284284493227358360640553641168408922653622214022623850881003475429664217649 = (137948857715477285265385213938682467219832462376669624122631293726207038280936510349283875394339332414001 : Int) * 2033807340896392682905714857390606943422755956284284493227358360640553641168408922653622214022623850881003475429664217649 := rfl
  have hBridge19 : (q11EdgeS001G001082F01LogP4 * (q11EdgeS001G001082F01LogY ^ 2)) = q11EdgeS001G001082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F01LogY ^ 2) 4 q11EdgeS001G001082F01LogP4 q11EdgeS001G001082F01LogP5 q11EdgeS001G001082F01LogP4_exact hBridge19
theorem q11EdgeS001G001082F01LogP6_exact : (q11EdgeS001G001082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G001082F01LogP6 := by
  have hBridge1 : q11EdgeS001G001082F01LogP6 = N3.frac (92824310163009146295923586914266049630800260354371038544906818543030388148907287872112062003452508413777442929030383478416801) (2344076455179628479586780747628210219000160854916014078323889993736000979869233137160360677287843964792395188947206603626287985241582953999279521) := rfl
  have hBridge2 : q11EdgeS001G001082F01LogP5 = N3.frac (137948857715477285265385213938682467219832462376669624122631293726207038280936510349283875394339332414001) (2033807340896392682905714857390606943422755956284284493227358360640553641168408922653622214022623850881003475429664217649) := rfl
  have hBridge3 : q11EdgeS001G001082F01LogY = N3.frac (-25940109849) (1073571517927) := rfl
  have hInt4 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25940109849 : Int) * (-25940109849 : Int) * (1152555804104082882377329 : Int) = (672889298978186802801 : Int) * 1073571517927 * 1073571517927 := rfl
  have hBridge8 : (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) = N3.frac (672889298978186802801) (1152555804104082882377329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F01LogY ^ 2) = (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) := pow_two q11EdgeS001G001082F01LogY
  have hBridge10 : (q11EdgeS001G001082F01LogY ^ 2) = N3.frac (672889298978186802801) (1152555804104082882377329) := hBridge9.trans hBridge8
  have hInt11 : (2033807340896392682905714857390606943422755956284284493227358360640553641168408922653622214022623850881003475429664217649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2344076455179628479586780747628210219000160854916014078323889993736000979869233137160360677287843964792395188947206603626287985241582953999279521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137948857715477285265385213938682467219832462376669624122631293726207038280936510349283875394339332414001 : Int) * (672889298978186802801 : Int) * (2344076455179628479586780747628210219000160854916014078323889993736000979869233137160360677287843964792395188947206603626287985241582953999279521 : Int) = (92824310163009146295923586914266049630800260354371038544906818543030388148907287872112062003452508413777442929030383478416801 : Int) * 2033807340896392682905714857390606943422755956284284493227358360640553641168408922653622214022623850881003475429664217649 * 1152555804104082882377329 := rfl
  have hBridge15 : (q11EdgeS001G001082F01LogP5 * (q11EdgeS001G001082F01LogY ^ 2)) = N3.frac (92824310163009146295923586914266049630800260354371038544906818543030388148907287872112062003452508413777442929030383478416801) (2344076455179628479586780747628210219000160854916014078323889993736000979869233137160360677287843964792395188947206603626287985241582953999279521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2344076455179628479586780747628210219000160854916014078323889993736000979869233137160360677287843964792395188947206603626287985241582953999279521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2344076455179628479586780747628210219000160854916014078323889993736000979869233137160360677287843964792395188947206603626287985241582953999279521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92824310163009146295923586914266049630800260354371038544906818543030388148907287872112062003452508413777442929030383478416801 : Int) * 2344076455179628479586780747628210219000160854916014078323889993736000979869233137160360677287843964792395188947206603626287985241582953999279521 = (92824310163009146295923586914266049630800260354371038544906818543030388148907287872112062003452508413777442929030383478416801 : Int) * 2344076455179628479586780747628210219000160854916014078323889993736000979869233137160360677287843964792395188947206603626287985241582953999279521 := rfl
  have hBridge19 : (q11EdgeS001G001082F01LogP5 * (q11EdgeS001G001082F01LogY ^ 2)) = q11EdgeS001G001082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F01LogY ^ 2) 5 q11EdgeS001G001082F01LogP5 q11EdgeS001G001082F01LogP6 q11EdgeS001G001082F01LogP5_exact hBridge19
def q11EdgeS001G001082F01LogPositive : QI := ⟨((748837355689 : Rat) / 274877906944), ((1497674711379 : Rat) / 549755813888)⟩
theorem q11EdgeS001G001082F01LogPositive_exact : logPos q11EdgeS001G001082F01LogArgument q11EdgeS001G001082F01LogK = q11EdgeS001G001082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G001082F01LogArgument q11EdgeS001G001082F01LogK q11EdgeS001G001082F01LogDown q11EdgeS001G001082F01LogUp q11EdgeS001G001082F01LogY q11EdgeS001G001082F01LogH0 q11EdgeS001G001082F01LogP6 q11EdgeS001G001082F01LogPositive
    q11EdgeS001G001082F01LogDown_exact q11EdgeS001G001082F01LogUp_exact q11EdgeS001G001082F01LogY_exact q11EdgeS001G001082F01LogH0_exact q11EdgeS001G001082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F01LogDown = N3.frac (523815704039) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G001082F01LogUp = N3.frac (1047631408079) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G001082F01LogY = N3.frac (-25940109849) (1073571517927) := rfl
  have hBridge7 : q11EdgeS001G001082F01LogH0 = N3.frac (783168260689664309969800802700052209925218049406113758300608563227873645442242400430117269161066003831867194212941813971788) (783015826245111182918700220095383673217761043169449529892532968846613151849837435221644552398710182589186338040420723794865) := rfl
  have hBridge8 : q11EdgeS001G001082F01LogP6 = N3.frac (92824310163009146295923586914266049630800260354371038544906818543030388148907287872112062003452508413777442929030383478416801) (2344076455179628479586780747628210219000160854916014078323889993736000979869233137160360677287843964792395188947206603626287985241582953999279521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (523815704039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523815704038 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G001082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1073571517927 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073571517926 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25940109849 : Int) * 1 < (0 : Int) * 1073571517927 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25940109848 rfl
  have hBridge16 : q11EdgeS001G001082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G001082F01LogY) = N3.frac (25940109849) (1073571517927) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25940109849) (1073571517927))
  have hInt18 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (783015826245111182918700220095383673217761043169449529892532968846613151849837435221644552398710182589186338040420723794865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (840623489142828097408911549521670038781844659531792906879743180547550283864391723299089475803933779639224103985905019126161225818044855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25940109849 : Int) * (783168260689664309969800802700052209925218049406113758300608563227873645442242400430117269161066003831867194212941813971788 : Int) * (840623489142828097408911549521670038781844659531792906879743180547550283864391723299089475803933779639224103985905019126161225818044855 : Int) = (-20315470712540160699551418694687730123495364276872100102508021693681104381463846052042686809989952213338089944663127751873503706940012 : Int) * 1073571517927 * 783015826245111182918700220095383673217761043169449529892532968846613151849837435221644552398710182589186338040420723794865 := rfl
  have hBridge22 : (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogH0) = N3.frac (-20315470712540160699551418694687730123495364276872100102508021693681104381463846052042686809989952213338089944663127751873503706940012) (840623489142828097408911549521670038781844659531792906879743180547550283864391723299089475803933779639224103985905019126161225818044855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (840623489142828097408911549521670038781844659531792906879743180547550283864391723299089475803933779639224103985905019126161225818044855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (840623489142828097408911549521670038781844659531792906879743180547550283864391723299089475803933779639224103985905019126161225818044855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-20315470712540160699551418694687730123495364276872100102508021693681104381463846052042686809989952213338089944663127751873503706940012 : Int) * (840623489142828097408911549521670038781844659531792906879743180547550283864391723299089475803933779639224103985905019126161225818044855 : Int) = (-40630941425080321399102837389375460246990728553744200205016043387362208762927692104085373619979904426676179889326255503747007413880024 : Int) * 1 * 840623489142828097408911549521670038781844659531792906879743180547550283864391723299089475803933779639224103985905019126161225818044855 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogH0)) = N3.frac (-40630941425080321399102837389375460246990728553744200205016043387362208762927692104085373619979904426676179889326255503747007413880024) (840623489142828097408911549521670038781844659531792906879743180547550283864391723299089475803933779639224103985905019126161225818044855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2344076455179628479586780747628210219000160854916014078323889993736000979869233137160360677287843964792395188947206603626287985241582953999279521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2516533718124135128277899340954557549858255785269351254166680448522525093664971989026696602730712438787297648424104566521552214956248785725295130624335472967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25940109849 : Int) * (92824310163009146295923586914266049630800260354371038544906818543030388148907287872112062003452508413777442929030383478416801 : Int) * (2516533718124135128277899340954557549858255785269351254166680448522525093664971989026696602730712438787297648424104566521552214956248785725295130624335472967 : Int) = (2407872802286104351307969305466160272634244647370184407159095992475318401927762816719252352007457085507983614617376458488726538547173049 : Int) * 1073571517927 * 2344076455179628479586780747628210219000160854916014078323889993736000979869233137160360677287843964792395188947206603626287985241582953999279521 := rfl
  have hBridge32 : ((-q11EdgeS001G001082F01LogY) * q11EdgeS001G001082F01LogP6) = N3.frac (2407872802286104351307969305466160272634244647370184407159095992475318401927762816719252352007457085507983614617376458488726538547173049) (2516533718124135128277899340954557549858255785269351254166680448522525093664971989026696602730712438787297648424104566521552214956248785725295130624335472967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1073571517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25940109849 : Int) * (-25940109849 : Int) * (1152555804104082882377329 : Int) = (672889298978186802801 : Int) * 1073571517927 * 1073571517927 := rfl
  have hBridge37 : (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) = N3.frac (672889298978186802801) (1152555804104082882377329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G001082F01LogY ^ 2) = (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogY) := pow_two q11EdgeS001G001082F01LogY
  have hBridge39 : (q11EdgeS001G001082F01LogY ^ 2) = N3.frac (672889298978186802801) (1152555804104082882377329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1152555804104082882377329 - (672889298978186802801 : Int) * 1) * (1152555804104082882377329 : Int) = (1151882914805104695574528 : Int) * 1 * 1152555804104082882377329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G001082F01LogY ^ 2)) = N3.frac (1151882914805104695574528) (1152555804104082882377329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2516533718124135128277899340954557549858255785269351254166680448522525093664971989026696602730712438787297648424104566521552214956248785725295130624335472967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1152555804104082882377329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2515064506305137946398927387021712610198163438712988959512072316957925420249644710110816540704017685590334008856209057618319005627150079017365597994503634944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1151882914805104695574528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2407872802286104351307969305466160272634244647370184407159095992475318401927762816719252352007457085507983614617376458488726538547173049 : Int) * 1152555804104082882377329 * (2515064506305137946398927387021712610198163438712988959512072316957925420249644710110816540704017685590334008856209057618319005627150079017365597994503634944 : Int) = (2407872802286104351307969305466160272634244647370184407159095992475318401927762816719252352007457085507983614617376458488726538547173049 : Int) * 2516533718124135128277899340954557549858255785269351254166680448522525093664971989026696602730712438787297648424104566521552214956248785725295130624335472967 * (1151882914805104695574528 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G001082F01LogY) * q11EdgeS001G001082F01LogP6) / ((1 : Rat) - (q11EdgeS001G001082F01LogY ^ 2))) = N3.frac (2407872802286104351307969305466160272634244647370184407159095992475318401927762816719252352007457085507983614617376458488726538547173049) (2515064506305137946398927387021712610198163438712988959512072316957925420249644710110816540704017685590334008856209057618319005627150079017365597994503634944) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2515064506305137946398927387021712610198163438712988959512072316957925420249644710110816540704017685590334008856209057618319005627150079017365597994503634944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1257532253152568973199463693510856305099081719356494479756036158478962710124822355055408270352008842795167004428104528809159502813575039508682798997251817472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2407872802286104351307969305466160272634244647370184407159095992475318401927762816719252352007457085507983614617376458488726538547173049 : Int) * (1257532253152568973199463693510856305099081719356494479756036158478962710124822355055408270352008842795167004428104528809159502813575039508682798997251817472 : Int) = (2407872802286104351307969305466160272634244647370184407159095992475318401927762816719252352007457085507983614617376458488726538547173049 : Int) * 1 * 2515064506305137946398927387021712610198163438712988959512072316957925420249644710110816540704017685590334008856209057618319005627150079017365597994503634944 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G001082F01LogY) * q11EdgeS001G001082F01LogP6) / ((1 : Rat) - (q11EdgeS001G001082F01LogY ^ 2)))) = N3.frac (2407872802286104351307969305466160272634244647370184407159095992475318401927762816719252352007457085507983614617376458488726538547173049) (1257532253152568973199463693510856305099081719356494479756036158478962710124822355055408270352008842795167004428104528809159502813575039508682798997251817472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G001082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G001082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G001082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G001082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1047631408079 : Int) * 549755813888 - (523815704039 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G001082F01LogUp - q11EdgeS001G001082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1047631408078 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (523815704039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1047631408078 : Int) = (1 : Int) * 1099511627776 * (523815704039 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G001082F01LogUp - q11EdgeS001G001082F01LogDown) / q11EdgeS001G001082F01LogDown) = N3.frac (1) (1047631408078) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (840623489142828097408911549521670038781844659531792906879743180547550283864391723299089475803933779639224103985905019126161225818044855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1257532253152568973199463693510856305099081719356494479756036158478962710124822355055408270352008842795167004428104528809159502813575039508682798997251817472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (484149917463739054681793522001679677463146461952250374706073921014400643398056606696332184085523404476139296704820243591526408583226390210842877613941949726720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-40630941425080321399102837389375460246990728553744200205016043387362208762927692104085373619979904426676179889326255503747007413880024 : Int) * 1257532253152568973199463693510856305099081719356494479756036158478962710124822355055408270352008842795167004428104528809159502813575039508682798997251817472 - (2407872802286104351307969305466160272634244647370184407159095992475318401927762816719252352007457085507983614617376458488726538547173049 : Int) * 840623489142828097408911549521670038781844659531792906879743180547550283864391723299089475803933779639224103985905019126161225818044855) * (484149917463739054681793522001679677463146461952250374706073921014400643398056606696332184085523404476139296704820243591526408583226390210842877613941949726720 : Int) = (-23401043619998497513027483200548734101346728812480008978777375280432090366853232191106154287153221186383005065529578423108174587113123323858815799637832838201 : Int) * 840623489142828097408911549521670038781844659531792906879743180547550283864391723299089475803933779639224103985905019126161225818044855 * 1257532253152568973199463693510856305099081719356494479756036158478962710124822355055408270352008842795167004428104528809159502813575039508682798997251817472 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082F01LogY) * q11EdgeS001G001082F01LogP6) / ((1 : Rat) - (q11EdgeS001G001082F01LogY ^ 2))))) = N3.frac (-23401043619998497513027483200548734101346728812480008978777375280432090366853232191106154287153221186383005065529578423108174587113123323858815799637832838201) (484149917463739054681793522001679677463146461952250374706073921014400643398056606696332184085523404476139296704820243591526408583226390210842877613941949726720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G001082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (484149917463739054681793522001679677463146461952250374706073921014400643398056606696332184085523404476139296704820243591526408583226390210842877613941949726720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (46172134157537370174579002571266143556894918627953565092666046239318909015470181150086611183693256805051736517412208899643555506060256024441039811510272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-23401043619998497513027483200548734101346728812480008978777375280432090366853232191106154287153221186383005065529578423108174587113123323858815799637832838201 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 484149917463739054681793522001679677463146461952250374706073921014400643398056606696332184085523404476139296704820243591526408583226390210842877613941949726720) * (46172134157537370174579002571266143556894918627953565092666046239318909015470181150086611183693256805051736517412208899643555506060256024441039811510272000000000000000000000 : Int) = (125784641019180804812905305164008711366763903052094248538591681421971616707427304513734404031140106322030405212987560628347739475797826026429026700611086998419523758851810071 : Int) * 484149917463739054681793522001679677463146461952250374706073921014400643398056606696332184085523404476139296704820243591526408583226390210842877613941949726720 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082F01LogY) * q11EdgeS001G001082F01LogP6) / ((1 : Rat) - (q11EdgeS001G001082F01LogY ^ 2))))) + ((q11EdgeS001G001082F01LogK : Rat) * L2.lo)) = N3.frac (125784641019180804812905305164008711366763903052094248538591681421971616707427304513734404031140106322030405212987560628347739475797826026429026700611086998419523758851810071) (46172134157537370174579002571266143556894918627953565092666046239318909015470181150086611183693256805051736517412208899643555506060256024441039811510272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (840623489142828097408911549521670038781844659531792906879743180547550283864391723299089475803933779639224103985905019126161225818044855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1257532253152568973199463693510856305099081719356494479756036158478962710124822355055408270352008842795167004428104528809159502813575039508682798997251817472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (484149917463739054681793522001679677463146461952250374706073921014400643398056606696332184085523404476139296704820243591526408583226390210842877613941949726720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-40630941425080321399102837389375460246990728553744200205016043387362208762927692104085373619979904426676179889326255503747007413880024 : Int) * 1257532253152568973199463693510856305099081719356494479756036158478962710124822355055408270352008842795167004428104528809159502813575039508682798997251817472 + (2407872802286104351307969305466160272634244647370184407159095992475318401927762816719252352007457085507983614617376458488726538547173049 : Int) * 840623489142828097408911549521670038781844659531792906879743180547550283864391723299089475803933779639224103985905019126161225818044855) * (484149917463739054681793522001679677463146461952250374706073921014400643398056606696332184085523404476139296704820243591526408583226390210842877613941949726720 : Int) = (-23401043619998497511173421142788433750839592447271065568849006901957048373340728276900159117668843817509180754483836467267027203857743450822496364956509590471 : Int) * 840623489142828097408911549521670038781844659531792906879743180547550283864391723299089475803933779639224103985905019126161225818044855 * 1257532253152568973199463693510856305099081719356494479756036158478962710124822355055408270352008842795167004428104528809159502813575039508682798997251817472 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082F01LogY) * q11EdgeS001G001082F01LogP6) / ((1 : Rat) - (q11EdgeS001G001082F01LogY ^ 2))))) = N3.frac (-23401043619998497511173421142788433750839592447271065568849006901957048373340728276900159117668843817509180754483836467267027203857743450822496364956509590471) (484149917463739054681793522001679677463146461952250374706073921014400643398056606696332184085523404476139296704820243591526408583226390210842877613941949726720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (484149917463739054681793522001679677463146461952250374706073921014400643398056606696332184085523404476139296704820243591526408583226390210842877613941949726720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1047631408078 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (484149917463739054681793522001679677463146461952250374706073921014400643398056606696332184085523404476139296704820243591526408583226390210842877613941949726720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-23401043619998497511173421142788433750839592447271065568849006901957048373340728276900159117668843817509180754483836467267027203857743450822496364956509590471 : Int) * 1047631408078 + (1 : Int) * 484149917463739054681793522001679677463146461952250374706073921014400643398056606696332184085523404476139296704820243591526408583226390210842877613941949726720) * (484149917463739054681793522001679677463146461952250374706073921014400643398056606696332184085523404476139296704820243591526408583226390210842877613941949726720 : Int) = (-23401043619536359860726335350619323037988103518007568033970119835423509766578392041109685012004501990289253856346218776971428445187776479569789357099093644231 : Int) * 484149917463739054681793522001679677463146461952250374706073921014400643398056606696332184085523404476139296704820243591526408583226390210842877613941949726720 * 1047631408078 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082F01LogY) * q11EdgeS001G001082F01LogP6) / ((1 : Rat) - (q11EdgeS001G001082F01LogY ^ 2))))) + ((q11EdgeS001G001082F01LogUp - q11EdgeS001G001082F01LogDown) / q11EdgeS001G001082F01LogDown)) = N3.frac (-23401043619536359860726335350619323037988103518007568033970119835423509766578392041109685012004501990289253856346218776971428445187776479569789357099093644231) (484149917463739054681793522001679677463146461952250374706073921014400643398056606696332184085523404476139296704820243591526408583226390210842877613941949726720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G001082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (484149917463739054681793522001679677463146461952250374706073921014400643398056606696332184085523404476139296704820243591526408583226390210842877613941949726720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (46172134157537370174579002571266143556894918627953565092666046239318909015470181150086611183693256805051736517412208899643555506060256024441039811510272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-23401043619536359860726335350619323037988103518007568033970119835423509766578392041109685012004501990289253856346218776971428445187776479569789357099093644231 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 484149917463739054681793522001679677463146461952250374706073921014400643398056606696332184085523404476139296704820243591526408583226390210842877613941949726720) * (46172134157537370174579002571266143556894918627953565092666046239318909015470181150086611183693256805051736517412208899643555506060256024441039811510272000000000000000000000 : Int) = (125784641019224877694054382342943225153278738350868887635296149318701809092061240044783567072134840668694746180692853641352166749428409581522327718073974262176597305304882409 : Int) * 484149917463739054681793522001679677463146461952250374706073921014400643398056606696332184085523404476139296704820243591526408583226390210842877613941949726720 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082F01LogY) * q11EdgeS001G001082F01LogP6) / ((1 : Rat) - (q11EdgeS001G001082F01LogY ^ 2))))) + ((q11EdgeS001G001082F01LogUp - q11EdgeS001G001082F01LogDown) / q11EdgeS001G001082F01LogDown)) + ((q11EdgeS001G001082F01LogK : Rat) * L2.hi)) = N3.frac (125784641019224877694054382342943225153278738350868887635296149318701809092061240044783567072134840668694746180692853641352166749428409581522327718073974262176597305304882409) (46172134157537370174579002571266143556894918627953565092666046239318909015470181150086611183693256805051736517412208899643555506060256024441039811510272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (46172134157537370174579002571266143556894918627953565092666046239318909015470181150086611183693256805051736517412208899643555506060256024441039811510272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2995349422756 : Int) * 46172134157537370174579002571266143556894918627953565092666046239318909015470181150086611183693256805051736517412208899643555506060256024441039811510272000000000000000000000 ≤ (125784641019180804812905305164008711366763903052094248538591681421971616707427304513734404031140106322030405212987560628347739475797826026429026700611086998419523758851810071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27154218967740915464954029123309634296899010544935542860131867169461753241463716332303844071971482950763092059902481171407308037997117160554599780450875433859779929200132096 rfl
  have hInt115 : (125784641019180804812905305164008711366763903052094248538591681421971616707427304513734404031140106322030405212987560628347739475797826026429026700611086998419523758851810071 : Int) * 1099511627776 < ((2995349422756 : Int)+1) * 46172134157537370174579002571266143556894918627953565092666046239318909015470181150086611183693256805051736517412208899643555506060256024441039811510272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19017915189796454709624973447956509259995908083018022232534179069857155774006464817782767111721773854288644457509727728236247468063138863886440031059396566140220070799867903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082F01LogY) * q11EdgeS001G001082F01LogP6) / ((1 : Rat) - (q11EdgeS001G001082F01LogY ^ 2))))) + ((q11EdgeS001G001082F01LogK : Rat) * L2.lo))) = N3.frac (2995349422756) 1099511627776 := root129_rdn_cert (2995349422756 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (46172134157537370174579002571266143556894918627953565092666046239318909015470181150086611183693256805051736517412208899643555506060256024441039811510272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2995349422758 : Int)-1) * 46172134157537370174579002571266143556894918627953565092666046239318909015470181150086611183693256805051736517412208899643555506060256024441039811510272000000000000000000000 < (125784641019224877694054382342943225153278738350868887635296149318701809092061240044783567072134840668694746180692853641352166749428409581522327718073974262176597305304882409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29440730103203579620916297270083408068250823321441752113214717644640389858901779468755812633883639441641123722027640195936438489349238399889737011259187928626497479858192383 rfl
  have hInt119 : (125784641019224877694054382342943225153278738350868887635296149318701809092061240044783567072134840668694746180692853641352166749428409581522327718073974262176597305304882409 : Int) * 1099511627776 ≤ (2995349422758 : Int) * 46172134157537370174579002571266143556894918627953565092666046239318909015470181150086611183693256805051736517412208899643555506060256024441039811510272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16731404054333790553662705301182735488644095306511812979451328594678519156568401681330798549809617363410612795384568703707117016711017624551302800251084071373502520141807616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082F01LogY) * q11EdgeS001G001082F01LogP6) / ((1 : Rat) - (q11EdgeS001G001082F01LogY ^ 2))))) + ((q11EdgeS001G001082F01LogUp - q11EdgeS001G001082F01LogDown) / q11EdgeS001G001082F01LogDown)) + ((q11EdgeS001G001082F01LogK : Rat) * L2.hi))) = N3.frac (2995349422758) 1099511627776 := root129_rup_cert (2995349422758 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G001082F01LogPositive.lo = N3.frac (748837355689) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G001082F01LogPositive.hi = N3.frac (1497674711379) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2995349422756 : Int) * 274877906944 = (748837355689 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082F01LogY) * q11EdgeS001G001082F01LogP6) / ((1 : Rat) - (q11EdgeS001G001082F01LogY ^ 2))))) + ((q11EdgeS001G001082F01LogK : Rat) * L2.lo))) = q11EdgeS001G001082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2995349422758 : Int) * 549755813888 = (1497674711379 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G001082F01LogY * q11EdgeS001G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082F01LogY) * q11EdgeS001G001082F01LogP6) / ((1 : Rat) - (q11EdgeS001G001082F01LogY ^ 2))))) + ((q11EdgeS001G001082F01LogUp - q11EdgeS001G001082F01LogDown) / q11EdgeS001G001082F01LogDown)) + ((q11EdgeS001G001082F01LogK : Rat) * L2.hi))) = q11EdgeS001G001082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G001082F01LogValue : QI := ⟨((748837355689 : Rat) / 274877906944), ((1497674711379 : Rat) / 549755813888)⟩
theorem q11EdgeS001G001082F01LogValue_exact : logI q11EdgeS001G001082F01LogArgument = q11EdgeS001G001082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G001082F01LogArgument q11EdgeS001G001082F01LogK q11EdgeS001G001082F01LogPositive q11EdgeS001G001082F01LogValue q11EdgeS001G001082F01LogK_exact q11EdgeS001G001082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F01LogArgument = N3.frac (611038847279944653413812118379814795097081) (40081148318636128665559733340702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40081148318636128665559733340702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40081148318636128665559733340702024999999 rfl
  have hInt7 : (0 : Int) * 40081148318636128665559733340702025000000 < (611038847279944653413812118379814795097081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 611038847279944653413812118379814795097080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G001082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082F01LogPositive.lo = N3.frac (748837355689) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G001082F01LogPositive.hi = N3.frac (1497674711379) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G001082F01LogValue.lo = N3.frac (748837355689) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G001082F01LogValue.hi = N3.frac (1497674711379) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (748837355689 : Int) * 274877906944 = (748837355689 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G001082F01LogPositive.lo = q11EdgeS001G001082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1497674711379 : Int) * 549755813888 = (1497674711379 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G001082F01LogPositive.hi = q11EdgeS001G001082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G001082F01AtanMagnitude : Rat := ((781553696259123491509 : Rat) / 14583111590000000000)
def q11EdgeS001G001082F01AtanReduced : Rat := ((14583111590000000000 : Rat) / 781553696259123491509)
def q11EdgeS001G001082F01AtanRatio : Rat := ((14583111590000000000 : Rat) / 781553696259123491509)
def q11EdgeS001G001082F01AtanDown : Rat := ((20515929793 : Rat) / 1099511627776)
def q11EdgeS001G001082F01AtanUp : Rat := ((10257964897 : Rat) / 549755813888)
def q11EdgeS001G001082F01AtanIndex : Nat := 0
theorem q11EdgeS001G001082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G001082F01AtanArgument = q11EdgeS001G001082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G001082F01AtanArgument = N3.frac (781553696259123491509) (14583111590000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt5 : (0 : Int) * 14583111590000000000 ≤ (781553696259123491509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 781553696259123491509 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G001082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G001082F01AtanMagnitude = N3.frac (781553696259123491509) (14583111590000000000) := rfl
  have hInt8 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (781553696259123491509 : Int) * 14583111590000000000 = (781553696259123491509 : Int) * 14583111590000000000 := rfl
  have hBridge11 : q11EdgeS001G001082F01AtanArgument = q11EdgeS001G001082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G001082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G001082F01AtanMagnitude = q11EdgeS001G001082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G001082F01AtanMagnitude = N3.frac (781553696259123491509) (14583111590000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt5 : (1 : Int) * 14583111590000000000 < (781553696259123491509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 766970584669123491508 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G001082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (781553696259123491509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (781553696259123491509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14583111590000000000 * (781553696259123491509 : Int) = (14583111590000000000 : Int) * 1 * (781553696259123491509 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G001082F01AtanMagnitude) = N3.frac (14583111590000000000) (781553696259123491509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G001082F01AtanReduced = N3.frac (14583111590000000000) (781553696259123491509) := rfl
  have hInt14 : (781553696259123491509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (781553696259123491509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14583111590000000000 : Int) * 781553696259123491509 = (14583111590000000000 : Int) * 781553696259123491509 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G001082F01AtanMagnitude) = q11EdgeS001G001082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G001082F01AtanIndex_exact : atIdx q11EdgeS001G001082F01AtanReduced = q11EdgeS001G001082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G001082F01AtanReduced = N3.frac (14583111590000000000) (781553696259123491509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (781553696259123491509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781553696259123491508 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (14583111590000000000 : Int) * 8 < (1 : Int) * 781553696259123491509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 664888803539123491508 rfl
  have hBridge13 : q11EdgeS001G001082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G001082F01AtanIndex]
theorem q11EdgeS001G001082F01AtanRatio_exact : (q11EdgeS001G001082F01AtanReduced - (q11EdgeS001G001082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G001082F01AtanReduced * ((q11EdgeS001G001082F01AtanIndex : Rat) / 4)) = q11EdgeS001G001082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G001082F01AtanReduced = N3.frac (14583111590000000000) (781553696259123491509) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G001082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G001082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G001082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G001082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (781553696259123491509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (781553696259123491509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14583111590000000000 : Int) * 1 - (0 : Int) * 781553696259123491509) * (781553696259123491509 : Int) = (14583111590000000000 : Int) * 781553696259123491509 * 1 := rfl
  have hBridge16 : (q11EdgeS001G001082F01AtanReduced - ((q11EdgeS001G001082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (14583111590000000000) (781553696259123491509) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (781553696259123491509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14583111590000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 781553696259123491509 * 1 := rfl
  have hBridge22 : (q11EdgeS001G001082F01AtanReduced * ((q11EdgeS001G001082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G001082F01AtanReduced * ((q11EdgeS001G001082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (781553696259123491509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (781553696259123491509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14583111590000000000 : Int) * 1 * (781553696259123491509 : Int) = (14583111590000000000 : Int) * 781553696259123491509 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082F01AtanReduced - ((q11EdgeS001G001082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082F01AtanReduced * ((q11EdgeS001G001082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14583111590000000000) (781553696259123491509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G001082F01AtanRatio = N3.frac (14583111590000000000) (781553696259123491509) := rfl
  have hInt35 : (781553696259123491509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (781553696259123491509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14583111590000000000 : Int) * 781553696259123491509 = (14583111590000000000 : Int) * 781553696259123491509 := rfl
  have hBridge38 : ((q11EdgeS001G001082F01AtanReduced - ((q11EdgeS001G001082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082F01AtanReduced * ((q11EdgeS001G001082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G001082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G001082F01AtanDown_exact : rdn q11EdgeS001G001082F01AtanRatio = q11EdgeS001G001082F01AtanDown := by
  have hBridge1 : q11EdgeS001G001082F01AtanRatio = N3.frac (14583111590000000000) (781553696259123491509) := rfl
  have hInt2 : 0 < (781553696259123491509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20515929793 : Int) * 781553696259123491509 ≤ (14583111590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 448127236324324372363 rfl
  have hInt4 : (14583111590000000000 : Int) * 1099511627776 < ((20515929793 : Int)+1) * 781553696259123491509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 333426459934799119145 rfl
  have hBridge5 : (rdn q11EdgeS001G001082F01AtanRatio) = N3.frac (20515929793) 1099511627776 := root129_rdn_cert (20515929793 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082F01AtanDown = N3.frac (20515929793) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20515929793 : Int) * 1099511627776 = (20515929793 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G001082F01AtanRatio) = q11EdgeS001G001082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G001082F01AtanUp_exact : rup q11EdgeS001G001082F01AtanRatio = q11EdgeS001G001082F01AtanUp := by
  have hBridge1 : q11EdgeS001G001082F01AtanRatio = N3.frac (14583111590000000000) (781553696259123491509) := rfl
  have hInt2 : 0 < (781553696259123491509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20515929794 : Int)-1) * 781553696259123491509 < (14583111590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 448127236324324372362 rfl
  have hInt4 : (14583111590000000000 : Int) * 1099511627776 ≤ (20515929794 : Int) * 781553696259123491509 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 333426459934799119146 rfl
  have hBridge5 : (rup q11EdgeS001G001082F01AtanRatio) = N3.frac (20515929794) 1099511627776 := root129_rup_cert (20515929794 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082F01AtanUp = N3.frac (10257964897) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20515929794 : Int) * 549755813888 = (10257964897 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G001082F01AtanRatio) = q11EdgeS001G001082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G001082F01AtanH0 : Rat := ((8946457648439253812381789033528405223957785814632271988762166039668598762723284369602932117154163184920130726707871602929733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G001082F01AtanH1 : Rat := ((2466549789996964098559615887210624809973109742924162521122588565315956968098195826191344221969904443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G001082F01AtanH2 : Rat := ((1224120598593291250427485822019226077846086930056331572490523309714857126213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G001082F01AtanH3 : Rat := ((144649492503056932910626064088047429126885593605439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G001082F01AtanH4 : Rat := ((13294395885383479176562295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G001082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082F01AtanP1 : Rat := ((420903375271305022849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G001082F01AtanP2 : Rat := ((177159651314777024616798846173096412076801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G001082F01AtanP3 : Rat := ((74567095200277140281545169605362960473745058390951414847826049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G001082F01AtanP4 : Rat := ((31385542053973376746945559877061678696199472270591206901833008217153699081922393601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G001082F01AtanP5 : Rat := ((13210280585236881637017404463087596059801273921565446584139296144243015631652826037905128693764076389249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G001082F01AtanP6 : Rat := ((5560251686607194131515543736862147544275712848979248742336072536595172840953060263396380732863914286348666083975581362950401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G001082F01AtanH6_exact : hsum (-q11EdgeS001G001082F01AtanDown ^ 2) 6 0 = q11EdgeS001G001082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G001082F01AtanDown = N3.frac (20515929793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20515929793 : Int) * (20515929793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420903375271305022849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F01AtanDown ^ 2) = (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) := pow_two q11EdgeS001G001082F01AtanDown
  have hBridge8 : (q11EdgeS001G001082F01AtanDown ^ 2) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F01AtanDown ^ 2)) = N3.frac (-420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G001082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G001082F01AtanH5_exact : hsum (-q11EdgeS001G001082F01AtanDown ^ 2) 5 1 = q11EdgeS001G001082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G001082F01AtanDown = N3.frac (20515929793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20515929793 : Int) * (20515929793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420903375271305022849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F01AtanDown ^ 2) = (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) := pow_two q11EdgeS001G001082F01AtanDown
  have hBridge8 : (q11EdgeS001G001082F01AtanDown ^ 2) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F01AtanDown ^ 2)) = N3.frac (-420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-420903375271305022849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F01AtanDown ^ 2)) * q11EdgeS001G001082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082F01AtanDown ^ 2)) * q11EdgeS001G001082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082F01AtanDown ^ 2)) * q11EdgeS001G001082F01AtanH6)) = q11EdgeS001G001082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F01AtanDown ^ 2) 5 0 q11EdgeS001G001082F01AtanH6 q11EdgeS001G001082F01AtanH5 q11EdgeS001G001082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3dd91d5b5a197c71 : q11EdgeS001G001082F01AtanH4 = N3.frac (13294395885383479176562295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G001082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F01AtanH4_exact : hsum (-q11EdgeS001G001082F01AtanDown ^ 2) 4 2 = q11EdgeS001G001082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G001082F01AtanDown = N3.frac (20515929793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20515929793 : Int) * (20515929793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420903375271305022849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F01AtanDown ^ 2) = (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) := pow_two q11EdgeS001G001082F01AtanDown
  have hBridge8 : (q11EdgeS001G001082F01AtanDown ^ 2) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F01AtanDown ^ 2)) = N3.frac (-420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F01AtanH4 = N3.frac (13294395885383479176562295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3dd91d5b5a197c71
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-420903375271305022849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-420903375271305022849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F01AtanDown ^ 2)) * q11EdgeS001G001082F01AtanH5) = N3.frac (-420903375271305022849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-420903375271305022849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294395885383479176562295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082F01AtanDown ^ 2)) * q11EdgeS001G001082F01AtanH5)) = N3.frac (13294395885383479176562295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294395885383479176562295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294395885383479176562295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082F01AtanDown ^ 2)) * q11EdgeS001G001082F01AtanH5)) = q11EdgeS001G001082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F01AtanDown ^ 2) 4 1 q11EdgeS001G001082F01AtanH5 q11EdgeS001G001082F01AtanH4 q11EdgeS001G001082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_96c01eca141e4560 : q11EdgeS001G001082F01AtanH3 = N3.frac (144649492503056932910626064088047429126885593605439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G001082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F01AtanH3_exact : hsum (-q11EdgeS001G001082F01AtanDown ^ 2) 3 3 = q11EdgeS001G001082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G001082F01AtanDown = N3.frac (20515929793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20515929793 : Int) * (20515929793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420903375271305022849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F01AtanDown ^ 2) = (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) := pow_two q11EdgeS001G001082F01AtanDown
  have hBridge8 : (q11EdgeS001G001082F01AtanDown ^ 2) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F01AtanDown ^ 2)) = N3.frac (-420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F01AtanH3 = N3.frac (144649492503056932910626064088047429126885593605439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_96c01eca141e4560
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F01AtanH4 = N3.frac (13294395885383479176562295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3dd91d5b5a197c71
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-420903375271305022849 : Int) * (13294395885383479176562295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-5595656100350855934104907266369974150246878455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F01AtanDown ^ 2)) * q11EdgeS001G001082F01AtanH4) = N3.frac (-5595656100350855934104907266369974150246878455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-5595656100350855934104907266369974150246878455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144649492503056932910626064088047429126885593605439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082F01AtanDown ^ 2)) * q11EdgeS001G001082F01AtanH4)) = N3.frac (144649492503056932910626064088047429126885593605439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144649492503056932910626064088047429126885593605439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144649492503056932910626064088047429126885593605439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082F01AtanDown ^ 2)) * q11EdgeS001G001082F01AtanH4)) = q11EdgeS001G001082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F01AtanDown ^ 2) 3 2 q11EdgeS001G001082F01AtanH4 q11EdgeS001G001082F01AtanH3 q11EdgeS001G001082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_57f07cf1336a6ef4 : q11EdgeS001G001082F01AtanH2 = N3.frac (1224120598593291250427485822019226077846086930056331572490523309714857126213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G001082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F01AtanH2_exact : hsum (-q11EdgeS001G001082F01AtanDown ^ 2) 2 4 = q11EdgeS001G001082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G001082F01AtanDown = N3.frac (20515929793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20515929793 : Int) * (20515929793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420903375271305022849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F01AtanDown ^ 2) = (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) := pow_two q11EdgeS001G001082F01AtanDown
  have hBridge8 : (q11EdgeS001G001082F01AtanDown ^ 2) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F01AtanDown ^ 2)) = N3.frac (-420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F01AtanH2 = N3.frac (1224120598593291250427485822019226077846086930056331572490523309714857126213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_57f07cf1336a6ef4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F01AtanH3 = N3.frac (144649492503056932910626064088047429126885593605439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_96c01eca141e4560
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-420903375271305022849 : Int) * (144649492503056932910626064088047429126885593605439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-60883459625817994747869199123290724471882095694473097549957556185675711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F01AtanDown ^ 2)) * q11EdgeS001G001082F01AtanH3) = N3.frac (-60883459625817994747869199123290724471882095694473097549957556185675711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-60883459625817994747869199123290724471882095694473097549957556185675711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224120598593291250427485822019226077846086930056331572490523309714857126213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082F01AtanDown ^ 2)) * q11EdgeS001G001082F01AtanH3)) = N3.frac (1224120598593291250427485822019226077846086930056331572490523309714857126213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224120598593291250427485822019226077846086930056331572490523309714857126213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224120598593291250427485822019226077846086930056331572490523309714857126213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082F01AtanDown ^ 2)) * q11EdgeS001G001082F01AtanH3)) = q11EdgeS001G001082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F01AtanDown ^ 2) 2 3 q11EdgeS001G001082F01AtanH3 q11EdgeS001G001082F01AtanH2 q11EdgeS001G001082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2f05bbecccae7449 : q11EdgeS001G001082F01AtanH1 = N3.frac (2466549789996964098559615887210624809973109742924162521122588565315956968098195826191344221969904443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G001082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F01AtanH1_exact : hsum (-q11EdgeS001G001082F01AtanDown ^ 2) 1 5 = q11EdgeS001G001082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G001082F01AtanDown = N3.frac (20515929793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20515929793 : Int) * (20515929793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420903375271305022849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F01AtanDown ^ 2) = (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) := pow_two q11EdgeS001G001082F01AtanDown
  have hBridge8 : (q11EdgeS001G001082F01AtanDown ^ 2) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F01AtanDown ^ 2)) = N3.frac (-420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F01AtanH1 = N3.frac (2466549789996964098559615887210624809973109742924162521122588565315956968098195826191344221969904443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f05bbecccae7449
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F01AtanH2 = N3.frac (1224120598593291250427485822019226077846086930056331572490523309714857126213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_57f07cf1336a6ef4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-420903375271305022849 : Int) * (1224120598593291250427485822019226077846086930056331572490523309714857126213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-515236491687046606634183415207882393013980397771428166244491718706815178444009085176988441840837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F01AtanDown ^ 2)) * q11EdgeS001G001082F01AtanH2) = N3.frac (-515236491687046606634183415207882393013980397771428166244491718706815178444009085176988441840837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-515236491687046606634183415207882393013980397771428166244491718706815178444009085176988441840837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466549789996964098559615887210624809973109742924162521122588565315956968098195826191344221969904443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082F01AtanDown ^ 2)) * q11EdgeS001G001082F01AtanH2)) = N3.frac (2466549789996964098559615887210624809973109742924162521122588565315956968098195826191344221969904443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466549789996964098559615887210624809973109742924162521122588565315956968098195826191344221969904443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466549789996964098559615887210624809973109742924162521122588565315956968098195826191344221969904443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082F01AtanDown ^ 2)) * q11EdgeS001G001082F01AtanH2)) = q11EdgeS001G001082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F01AtanDown ^ 2) 1 4 q11EdgeS001G001082F01AtanH2 q11EdgeS001G001082F01AtanH1 q11EdgeS001G001082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_30780888b5b962a0 : q11EdgeS001G001082F01AtanH0 = N3.frac (8946457648439253812381789033528405223957785814632271988762166039668598762723284369602932117154163184920130726707871602929733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G001082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F01AtanH0_exact : hsum (-q11EdgeS001G001082F01AtanDown ^ 2) 0 6 = q11EdgeS001G001082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G001082F01AtanDown = N3.frac (20515929793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20515929793 : Int) * (20515929793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420903375271305022849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F01AtanDown ^ 2) = (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) := pow_two q11EdgeS001G001082F01AtanDown
  have hBridge8 : (q11EdgeS001G001082F01AtanDown ^ 2) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F01AtanDown ^ 2)) = N3.frac (-420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F01AtanH0 = N3.frac (8946457648439253812381789033528405223957785814632271988762166039668598762723284369602932117154163184920130726707871602929733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_30780888b5b962a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F01AtanH1 = N3.frac (2466549789996964098559615887210624809973109742924162521122588565315956968098195826191344221969904443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f05bbecccae7449
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-420903375271305022849 : Int) * (2466549789996964098559615887210624809973109742924162521122588565315956968098195826191344221969904443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1038179131884450775970897462030920594644757520987483196068630744745247565070369788789031961514401005273764177698461618107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F01AtanDown ^ 2)) * q11EdgeS001G001082F01AtanH1) = N3.frac (-1038179131884450775970897462030920594644757520987483196068630744745247565070369788789031961514401005273764177698461618107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1038179131884450775970897462030920594644757520987483196068630744745247565070369788789031961514401005273764177698461618107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946457648439253812381789033528405223957785814632271988762166039668598762723284369602932117154163184920130726707871602929733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082F01AtanDown ^ 2)) * q11EdgeS001G001082F01AtanH1)) = N3.frac (8946457648439253812381789033528405223957785814632271988762166039668598762723284369602932117154163184920130726707871602929733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946457648439253812381789033528405223957785814632271988762166039668598762723284369602932117154163184920130726707871602929733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946457648439253812381789033528405223957785814632271988762166039668598762723284369602932117154163184920130726707871602929733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082F01AtanDown ^ 2)) * q11EdgeS001G001082F01AtanH1)) = q11EdgeS001G001082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F01AtanDown ^ 2) 0 5 q11EdgeS001G001082F01AtanH1 q11EdgeS001G001082F01AtanH0 q11EdgeS001G001082F01AtanH1_exact hBridge33
theorem q11EdgeS001G001082F01AtanP0_exact : (q11EdgeS001G001082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G001082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G001082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_11f41a48c5218f61 : q11EdgeS001G001082F01AtanP1 = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G001082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F01AtanP1_exact : (q11EdgeS001G001082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G001082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G001082F01AtanP1 = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_11f41a48c5218f61
  have hBridge2 : q11EdgeS001G001082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082F01AtanDown = N3.frac (20515929793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20515929793 : Int) * (20515929793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420903375271305022849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F01AtanDown ^ 2) = (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) := pow_two q11EdgeS001G001082F01AtanDown
  have hBridge10 : (q11EdgeS001G001082F01AtanDown ^ 2) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (420903375271305022849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420903375271305022849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F01AtanP0 * (q11EdgeS001G001082F01AtanDown ^ 2)) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (420903375271305022849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (420903375271305022849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F01AtanP0 * (q11EdgeS001G001082F01AtanDown ^ 2)) = q11EdgeS001G001082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F01AtanDown ^ 2) 0 q11EdgeS001G001082F01AtanP0 q11EdgeS001G001082F01AtanP1 q11EdgeS001G001082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_64f590b96bab0d58 : q11EdgeS001G001082F01AtanP2 = N3.frac (177159651314777024616798846173096412076801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G001082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F01AtanP2_exact : (q11EdgeS001G001082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G001082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G001082F01AtanP2 = N3.frac (177159651314777024616798846173096412076801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_64f590b96bab0d58
  have hBridge2 : q11EdgeS001G001082F01AtanP1 = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_11f41a48c5218f61
  have hBridge3 : q11EdgeS001G001082F01AtanDown = N3.frac (20515929793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20515929793 : Int) * (20515929793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420903375271305022849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F01AtanDown ^ 2) = (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) := pow_two q11EdgeS001G001082F01AtanDown
  have hBridge10 : (q11EdgeS001G001082F01AtanDown ^ 2) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (420903375271305022849 : Int) * (420903375271305022849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (177159651314777024616798846173096412076801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F01AtanP1 * (q11EdgeS001G001082F01AtanDown ^ 2)) = N3.frac (177159651314777024616798846173096412076801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (177159651314777024616798846173096412076801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (177159651314777024616798846173096412076801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F01AtanP1 * (q11EdgeS001G001082F01AtanDown ^ 2)) = q11EdgeS001G001082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F01AtanDown ^ 2) 1 q11EdgeS001G001082F01AtanP1 q11EdgeS001G001082F01AtanP2 q11EdgeS001G001082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a918f9ffad35afe4 : q11EdgeS001G001082F01AtanP3 = N3.frac (74567095200277140281545169605362960473745058390951414847826049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G001082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F01AtanP3_exact : (q11EdgeS001G001082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G001082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G001082F01AtanP3 = N3.frac (74567095200277140281545169605362960473745058390951414847826049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a918f9ffad35afe4
  have hBridge2 : q11EdgeS001G001082F01AtanP2 = N3.frac (177159651314777024616798846173096412076801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_64f590b96bab0d58
  have hBridge3 : q11EdgeS001G001082F01AtanDown = N3.frac (20515929793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20515929793 : Int) * (20515929793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420903375271305022849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F01AtanDown ^ 2) = (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) := pow_two q11EdgeS001G001082F01AtanDown
  have hBridge10 : (q11EdgeS001G001082F01AtanDown ^ 2) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (177159651314777024616798846173096412076801 : Int) * (420903375271305022849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (74567095200277140281545169605362960473745058390951414847826049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F01AtanP2 * (q11EdgeS001G001082F01AtanDown ^ 2)) = N3.frac (74567095200277140281545169605362960473745058390951414847826049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74567095200277140281545169605362960473745058390951414847826049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (74567095200277140281545169605362960473745058390951414847826049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F01AtanP2 * (q11EdgeS001G001082F01AtanDown ^ 2)) = q11EdgeS001G001082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F01AtanDown ^ 2) 2 q11EdgeS001G001082F01AtanP2 q11EdgeS001G001082F01AtanP3 q11EdgeS001G001082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e7fea54fb69e5f9d : q11EdgeS001G001082F01AtanP4 = N3.frac (31385542053973376746945559877061678696199472270591206901833008217153699081922393601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G001082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F01AtanP4_exact : (q11EdgeS001G001082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G001082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G001082F01AtanP4 = N3.frac (31385542053973376746945559877061678696199472270591206901833008217153699081922393601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e7fea54fb69e5f9d
  have hBridge2 : q11EdgeS001G001082F01AtanP3 = N3.frac (74567095200277140281545169605362960473745058390951414847826049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a918f9ffad35afe4
  have hBridge3 : q11EdgeS001G001082F01AtanDown = N3.frac (20515929793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20515929793 : Int) * (20515929793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420903375271305022849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F01AtanDown ^ 2) = (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) := pow_two q11EdgeS001G001082F01AtanDown
  have hBridge10 : (q11EdgeS001G001082F01AtanDown ^ 2) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74567095200277140281545169605362960473745058390951414847826049 : Int) * (420903375271305022849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (31385542053973376746945559877061678696199472270591206901833008217153699081922393601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F01AtanP3 * (q11EdgeS001G001082F01AtanDown ^ 2)) = N3.frac (31385542053973376746945559877061678696199472270591206901833008217153699081922393601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31385542053973376746945559877061678696199472270591206901833008217153699081922393601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (31385542053973376746945559877061678696199472270591206901833008217153699081922393601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F01AtanP3 * (q11EdgeS001G001082F01AtanDown ^ 2)) = q11EdgeS001G001082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F01AtanDown ^ 2) 3 q11EdgeS001G001082F01AtanP3 q11EdgeS001G001082F01AtanP4 q11EdgeS001G001082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6be9ac127ae14f89 : q11EdgeS001G001082F01AtanP5 = N3.frac (13210280585236881637017404463087596059801273921565446584139296144243015631652826037905128693764076389249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G001082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F01AtanP5_exact : (q11EdgeS001G001082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G001082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G001082F01AtanP5 = N3.frac (13210280585236881637017404463087596059801273921565446584139296144243015631652826037905128693764076389249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6be9ac127ae14f89
  have hBridge2 : q11EdgeS001G001082F01AtanP4 = N3.frac (31385542053973376746945559877061678696199472270591206901833008217153699081922393601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e7fea54fb69e5f9d
  have hBridge3 : q11EdgeS001G001082F01AtanDown = N3.frac (20515929793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20515929793 : Int) * (20515929793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420903375271305022849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F01AtanDown ^ 2) = (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) := pow_two q11EdgeS001G001082F01AtanDown
  have hBridge10 : (q11EdgeS001G001082F01AtanDown ^ 2) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31385542053973376746945559877061678696199472270591206901833008217153699081922393601 : Int) * (420903375271305022849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (13210280585236881637017404463087596059801273921565446584139296144243015631652826037905128693764076389249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F01AtanP4 * (q11EdgeS001G001082F01AtanDown ^ 2)) = N3.frac (13210280585236881637017404463087596059801273921565446584139296144243015631652826037905128693764076389249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13210280585236881637017404463087596059801273921565446584139296144243015631652826037905128693764076389249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (13210280585236881637017404463087596059801273921565446584139296144243015631652826037905128693764076389249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F01AtanP4 * (q11EdgeS001G001082F01AtanDown ^ 2)) = q11EdgeS001G001082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F01AtanDown ^ 2) 4 q11EdgeS001G001082F01AtanP4 q11EdgeS001G001082F01AtanP5 q11EdgeS001G001082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f49233e06deca904 : q11EdgeS001G001082F01AtanP6 = N3.frac (5560251686607194131515543736862147544275712848979248742336072536595172840953060263396380732863914286348666083975581362950401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G001082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F01AtanP6_exact : (q11EdgeS001G001082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G001082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G001082F01AtanP6 = N3.frac (5560251686607194131515543736862147544275712848979248742336072536595172840953060263396380732863914286348666083975581362950401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f49233e06deca904
  have hBridge2 : q11EdgeS001G001082F01AtanP5 = N3.frac (13210280585236881637017404463087596059801273921565446584139296144243015631652826037905128693764076389249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6be9ac127ae14f89
  have hBridge3 : q11EdgeS001G001082F01AtanDown = N3.frac (20515929793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20515929793 : Int) * (20515929793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420903375271305022849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F01AtanDown ^ 2) = (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanDown) := pow_two q11EdgeS001G001082F01AtanDown
  have hBridge10 : (q11EdgeS001G001082F01AtanDown ^ 2) = N3.frac (420903375271305022849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13210280585236881637017404463087596059801273921565446584139296144243015631652826037905128693764076389249 : Int) * (420903375271305022849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5560251686607194131515543736862147544275712848979248742336072536595172840953060263396380732863914286348666083975581362950401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F01AtanP5 * (q11EdgeS001G001082F01AtanDown ^ 2)) = N3.frac (5560251686607194131515543736862147544275712848979248742336072536595172840953060263396380732863914286348666083975581362950401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5560251686607194131515543736862147544275712848979248742336072536595172840953060263396380732863914286348666083975581362950401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5560251686607194131515543736862147544275712848979248742336072536595172840953060263396380732863914286348666083975581362950401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F01AtanP5 * (q11EdgeS001G001082F01AtanDown ^ 2)) = q11EdgeS001G001082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F01AtanDown ^ 2) 5 q11EdgeS001G001082F01AtanP5 q11EdgeS001G001082F01AtanP6 q11EdgeS001G001082F01AtanP5_exact hBridge19
def q11EdgeS001G001082F01AtanSeries : QI := ⟨((2884598145723096673177070134840245308807508422074651191210085009659219578368041468785708745947440736792711057681324166577481169902083331864190085508288047596727 : Rat) / (45045 * 2 ^ 520)), ((2884598145863715836626844535874139888243415897229773029414431980584713979527224076108882032291385040048442357489699506986365690827076225786774368590232263736137 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G001082F01AtanShifted : QI := ⟨((2884598145723096673177070134840245308807508422074651191210085009659219578368041468785708745947440736792711057681324166577481169902083331864190085508288047596727 : Rat) / (45045 * 2 ^ 520)), ((2884598145863715836626844535874139888243415897229773029414431980584713979527224076108882032291385040048442357489699506986365690827076225786774368590232263736137 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G001082F01AtanPositive : QI := ⟨((4577255252394833077465181560200724423131732054248524955639323433478278123305064260954825093648189272969751244306288691640026844167174609965309487904973014315907505644427249307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4577255252397515175171458194942228193310799795239958580515042527824570282987807650534992964514665576936757604309614409403570264992971996746015696762615422814495180600957499749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G001082F01AtanValue : QI := ⟨((853297638425 : Rat) / 549755813888), ((426648819213 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_eb5b251d62532128 : q11EdgeS001G001082F01AtanSeries.lo = N3.frac (2884598145723096673177070134840245308807508422074651191210085009659219578368041468785708745947440736792711057681324166577481169902083331864190085508288047596727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f88b266b54b836f2 : q11EdgeS001G001082F01AtanSeries.hi = N3.frac (2884598145863715836626844535874139888243415897229773029414431980584713979527224076108882032291385040048442357489699506986365690827076225786774368590232263736137) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F01AtanSeries_exact : atser q11EdgeS001G001082F01AtanRatio = q11EdgeS001G001082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G001082F01AtanRatio q11EdgeS001G001082F01AtanDown q11EdgeS001G001082F01AtanUp q11EdgeS001G001082F01AtanH0 q11EdgeS001G001082F01AtanP6 q11EdgeS001G001082F01AtanSeries
    q11EdgeS001G001082F01AtanDown_exact q11EdgeS001G001082F01AtanUp_exact q11EdgeS001G001082F01AtanH0_exact q11EdgeS001G001082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F01AtanDown = N3.frac (20515929793) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G001082F01AtanUp = N3.frac (10257964897) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G001082F01AtanH0 = N3.frac (8946457648439253812381789033528405223957785814632271988762166039668598762723284369602932117154163184920130726707871602929733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_30780888b5b962a0
  have hBridge7 : q11EdgeS001G001082F01AtanP6 = N3.frac (5560251686607194131515543736862147544275712848979248742336072536595172840953060263396380732863914286348666083975581362950401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f49233e06deca904
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (20515929793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20515929793 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G001082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (20515929793 : Int) * (8946457648439253812381789033528405223957785814632271988762166039668598762723284369602932117154163184920130726707871602929733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (183544897011427607240132377923606084645972375368727004233525083444449825202717567613148018602479662859486678301520763826164775340235269 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanH0) = N3.frac (183544897011427607240132377923606084645972375368727004233525083444449825202717567613148018602479662859486678301520763826164775340235269) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20515929793 : Int) * (5560251686607194131515543736862147544275712848979248742336072536595172840953060263396380732863914286348666083975581362950401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (114073733233843033170894503993684685137567883844686278911650410972141989267693339572338234845733953321898931698043269568649678257196993 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanP6) = N3.frac (114073733233843033170894503993684685137567883844686278911650410972141989267693339572338234845733953321898931698043269568649678257196993) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (114073733233843033170894503993684685137567883844686278911650410972141989267693339572338234845733953321898931698043269568649678257196993 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (114073733233843033170894503993684685137567883844686278911650410972141989267693339572338234845733953321898931698043269568649678257196993 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanP6) / (13 : Rat)) = N3.frac (114073733233843033170894503993684685137567883844686278911650410972141989267693339572338234845733953321898931698043269568649678257196993) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((183544897011427607240132377923606084645972375368727004233525083444449825202717567613148018602479662859486678301520763826164775340235269 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (114073733233843033170894503993684685137567883844686278911650410972141989267693339572338234845733953321898931698043269568649678257196993 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2884598145723096673177070134840245308807508422074651191210085009659219578368041468785708745947440736792711057681324166577481169902083331864190085508288047596727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanH0) - ((q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanP6) / (13 : Rat))) = N3.frac (2884598145723096673177070134840245308807508422074651191210085009659219578368041468785708745947440736792711057681324166577481169902083331864190085508288047596727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((183544897011427607240132377923606084645972375368727004233525083444449825202717567613148018602479662859486678301520763826164775340235269 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (114073733233843033170894503993684685137567883844686278911650410972141989267693339572338234845733953321898931698043269568649678257196993 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2884598145723096673177860665811555841027382720987327426078088355094263254280899206133745689933065851635947361648805102874001929498750771722300827778610422758217 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanH0) + ((q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanP6) / (13 : Rat))) = N3.frac (2884598145723096673177860665811555841027382720987327426078088355094263254280899206133745689933065851635947361648805102874001929498750771722300827778610422758217) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10257964897 : Int) * 1099511627776 - (20515929793 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G001082F01AtanUp - q11EdgeS001G001082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2884598145723096673177860665811555841027382720987327426078088355094263254280899206133745689933065851635947361648805102874001929498750771722300827778610422758217 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2884598145863715836626844535874139888243415897229773029414431980584713979527224076108882032291385040048442357489699506986365690827076225786774368590232263736137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanH0) + ((q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G001082F01AtanUp - q11EdgeS001G001082F01AtanDown)) = N3.frac (2884598145863715836626844535874139888243415897229773029414431980584713979527224076108882032291385040048442357489699506986365690827076225786774368590232263736137) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G001082F01AtanSeries.lo = N3.frac (2884598145723096673177070134840245308807508422074651191210085009659219578368041468785708745947440736792711057681324166577481169902083331864190085508288047596727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb5b251d62532128
  have hBridge52 : q11EdgeS001G001082F01AtanSeries.hi = N3.frac (2884598145863715836626844535874139888243415897229773029414431980584713979527224076108882032291385040048442357489699506986365690827076225786774368590232263736137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f88b266b54b836f2
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2884598145723096673177070134840245308807508422074651191210085009659219578368041468785708745947440736792711057681324166577481169902083331864190085508288047596727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2884598145723096673177070134840245308807508422074651191210085009659219578368041468785708745947440736792711057681324166577481169902083331864190085508288047596727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanH0) - ((q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanP6) / (13 : Rat))) = q11EdgeS001G001082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2884598145863715836626844535874139888243415897229773029414431980584713979527224076108882032291385040048442357489699506986365690827076225786774368590232263736137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2884598145863715836626844535874139888243415897229773029414431980584713979527224076108882032291385040048442357489699506986365690827076225786774368590232263736137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanH0) + ((q11EdgeS001G001082F01AtanDown * q11EdgeS001G001082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G001082F01AtanUp - q11EdgeS001G001082F01AtanDown)) = q11EdgeS001G001082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_feace9751c413ddf : q11EdgeS001G001082F01AtanShifted.lo = N3.frac (2884598145723096673177070134840245308807508422074651191210085009659219578368041468785708745947440736792711057681324166577481169902083331864190085508288047596727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ec0a2224036f4ae : q11EdgeS001G001082F01AtanShifted.hi = N3.frac (2884598145863715836626844535874139888243415897229773029414431980584713979527224076108882032291385040048442357489699506986365690827076225786774368590232263736137) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F01AtanShifted_exact : atanS q11EdgeS001G001082F01AtanReduced = q11EdgeS001G001082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G001082F01AtanReduced q11EdgeS001G001082F01AtanRatio q11EdgeS001G001082F01AtanIndex q11EdgeS001G001082F01AtanSeries q11EdgeS001G001082F01AtanShifted
    q11EdgeS001G001082F01AtanIndex_exact q11EdgeS001G001082F01AtanRatio_exact q11EdgeS001G001082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F01AtanSeries.lo = N3.frac (2884598145723096673177070134840245308807508422074651191210085009659219578368041468785708745947440736792711057681324166577481169902083331864190085508288047596727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb5b251d62532128
  have hBridge5 : q11EdgeS001G001082F01AtanSeries.hi = N3.frac (2884598145863715836626844535874139888243415897229773029414431980584713979527224076108882032291385040048442357489699506986365690827076225786774368590232263736137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f88b266b54b836f2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2884598145723096673177070134840245308807508422074651191210085009659219578368041468785708745947440736792711057681324166577481169902083331864190085508288047596727 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2884598145723096673177070134840245308807508422074651191210085009659219578368041468785708745947440736792711057681324166577481169902083331864190085508288047596727 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G001082F01AtanSeries.lo) = N3.frac (2884598145723096673177070134840245308807508422074651191210085009659219578368041468785708745947440736792711057681324166577481169902083331864190085508288047596727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2884598145863715836626844535874139888243415897229773029414431980584713979527224076108882032291385040048442357489699506986365690827076225786774368590232263736137 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2884598145863715836626844535874139888243415897229773029414431980584713979527224076108882032291385040048442357489699506986365690827076225786774368590232263736137 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G001082F01AtanSeries.hi) = N3.frac (2884598145863715836626844535874139888243415897229773029414431980584713979527224076108882032291385040048442357489699506986365690827076225786774368590232263736137) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G001082F01AtanShifted.lo = N3.frac (2884598145723096673177070134840245308807508422074651191210085009659219578368041468785708745947440736792711057681324166577481169902083331864190085508288047596727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_feace9751c413ddf
  have hBridge17 : q11EdgeS001G001082F01AtanShifted.hi = N3.frac (2884598145863715836626844535874139888243415897229773029414431980584713979527224076108882032291385040048442357489699506986365690827076225786774368590232263736137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ec0a2224036f4ae
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2884598145723096673177070134840245308807508422074651191210085009659219578368041468785708745947440736792711057681324166577481169902083331864190085508288047596727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2884598145723096673177070134840245308807508422074651191210085009659219578368041468785708745947440736792711057681324166577481169902083331864190085508288047596727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G001082F01AtanSeries.lo) = q11EdgeS001G001082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2884598145863715836626844535874139888243415897229773029414431980584713979527224076108882032291385040048442357489699506986365690827076225786774368590232263736137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2884598145863715836626844535874139888243415897229773029414431980584713979527224076108882032291385040048442357489699506986365690827076225786774368590232263736137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G001082F01AtanSeries.hi) = q11EdgeS001G001082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G001082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_81643cbe952e52d4 : q11EdgeS001G001082F01AtanPositive.lo = N3.frac (4577255252394833077465181560200724423131732054248524955639323433478278123305064260954825093648189272969751244306288691640026844167174609965309487904973014315907505644427249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f87e79e2218225d8 : q11EdgeS001G001082F01AtanPositive.hi = N3.frac (4577255252397515175171458194942228193310799795239958580515042527824570282987807650534992964514665576936757604309614409403570264992971996746015696762615422814495180600957499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F01AtanPositive_exact : atanP q11EdgeS001G001082F01AtanMagnitude = q11EdgeS001G001082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G001082F01AtanMagnitude q11EdgeS001G001082F01AtanReduced q11EdgeS001G001082F01AtanShifted q11EdgeS001G001082F01AtanPositive
    q11EdgeS001G001082F01AtanReduced_exact q11EdgeS001G001082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F01AtanMagnitude = N3.frac (781553696259123491509) (14583111590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt7 : (1 : Int) * 14583111590000000000 < (781553696259123491509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 766970584669123491508 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G001082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G001082F01AtanShifted.lo = N3.frac (2884598145723096673177070134840245308807508422074651191210085009659219578368041468785708745947440736792711057681324166577481169902083331864190085508288047596727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_feace9751c413ddf
  have hBridge24 : q11EdgeS001G001082F01AtanShifted.hi = N3.frac (2884598145863715836626844535874139888243415897229773029414431980584713979527224076108882032291385040048442357489699506986365690827076225786774368590232263736137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ec0a2224036f4ae
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2884598145863715836626844535874139888243415897229773029414431980584713979527224076108882032291385040048442357489699506986365690827076225786774368590232263736137 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4577255252394833077465181560200724423131732054248524955639323433478278123305064260954825093648189272969751244306288691640026844167174609965309487904973014315907505644427249307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082F01AtanShifted.hi) = N3.frac (4577255252394833077465181560200724423131732054248524955639323433478278123305064260954825093648189272969751244306288691640026844167174609965309487904973014315907505644427249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2884598145723096673177070134840245308807508422074651191210085009659219578368041468785708745947440736792711057681324166577481169902083331864190085508288047596727 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4577255252397515175171458194942228193310799795239958580515042527824570282987807650534992964514665576936757604309614409403570264992971996746015696762615422814495180600957499749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082F01AtanShifted.lo) = N3.frac (4577255252397515175171458194942228193310799795239958580515042527824570282987807650534992964514665576936757604309614409403570264992971996746015696762615422814495180600957499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G001082F01AtanPositive.lo = N3.frac (4577255252394833077465181560200724423131732054248524955639323433478278123305064260954825093648189272969751244306288691640026844167174609965309487904973014315907505644427249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81643cbe952e52d4
  have hBridge46 : q11EdgeS001G001082F01AtanPositive.hi = N3.frac (4577255252397515175171458194942228193310799795239958580515042527824570282987807650534992964514665576936757604309614409403570264992971996746015696762615422814495180600957499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f87e79e2218225d8
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4577255252394833077465181560200724423131732054248524955639323433478278123305064260954825093648189272969751244306288691640026844167174609965309487904973014315907505644427249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4577255252394833077465181560200724423131732054248524955639323433478278123305064260954825093648189272969751244306288691640026844167174609965309487904973014315907505644427249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082F01AtanShifted.hi) = q11EdgeS001G001082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4577255252397515175171458194942228193310799795239958580515042527824570282987807650534992964514665576936757604309614409403570264992971996746015696762615422814495180600957499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4577255252397515175171458194942228193310799795239958580515042527824570282987807650534992964514665576936757604309614409403570264992971996746015696762615422814495180600957499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082F01AtanShifted.lo) = q11EdgeS001G001082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G001082F01AtanValue_exact : atanI q11EdgeS001G001082F01AtanArgument = q11EdgeS001G001082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G001082F01AtanArgument q11EdgeS001G001082F01AtanMagnitude q11EdgeS001G001082F01AtanPositive q11EdgeS001G001082F01AtanValue
    q11EdgeS001G001082F01AtanMagnitude_exact q11EdgeS001G001082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F01AtanArgument = N3.frac (781553696259123491509) (14583111590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt7 : (0 : Int) * 14583111590000000000 ≤ (781553696259123491509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 781553696259123491509 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G001082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082F01AtanPositive.lo = N3.frac (4577255252394833077465181560200724423131732054248524955639323433478278123305064260954825093648189272969751244306288691640026844167174609965309487904973014315907505644427249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81643cbe952e52d4
  have hBridge10 : q11EdgeS001G001082F01AtanPositive.hi = N3.frac (4577255252397515175171458194942228193310799795239958580515042527824570282987807650534992964514665576936757604309614409403570264992971996746015696762615422814495180600957499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f87e79e2218225d8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1706595276850 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4577255252394833077465181560200724423131732054248524955639323433478278123305064260954825093648189272969751244306288691640026844167174609965309487904973014315907505644427249307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2604576196084883226091962336074140303909075993010906251623077529591361228111171978484280529428622076392752477335451208982914610803112479339410322910901581760112748749737951232 rfl
  have hInt13 : (4577255252394833077465181560200724423131732054248524955639323433478278123305064260954825093648189272969751244306288691640026844167174609965309487904973014315907505644427249307 : Int) * 1099511627776 < ((1706595276850 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 344421402568750984602920261797843772322896826269290817222419663926445709069799328010057496747784978784481336395067658989289215619075671262333347594367256639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G001082F01AtanPositive.lo) = N3.frac (1706595276850) 1099511627776 := root129_rdn_cert (1706595276850 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1706595276852 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4577255252397515175171458194942228193310799795239958580515042527824570282987807650534992964514665576936757604309614409403570264992971996746015696762615422814495180600957499749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2604576212313747612183283073829935127339448132692776305993791458913258305524293615725471027347544106216839375322117242838573656802272380633900678416903431865878453218101428223 rfl
  have hInt17 : (4577255252397515175171458194942228193310799795239958580515042527824570282987807650534992964514665576936757604309614409403570264992971996746015696762615422814495180600957499749 : Int) * 1099511627776 ≤ (1706595276852 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 344421386339886598511599524042048948892524686587420762851705734604548631656677690768866998828862948960394438408401625133630169619915769967842992088365406534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G001082F01AtanPositive.hi) = N3.frac (1706595276852) 1099511627776 := root129_rup_cert (1706595276852 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G001082F01AtanValue.lo = N3.frac (853297638425) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G001082F01AtanValue.hi = N3.frac (426648819213) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1706595276850 : Int) * 549755813888 = (853297638425 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G001082F01AtanPositive.lo) = q11EdgeS001G001082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1706595276852 : Int) * 274877906944 = (426648819213 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G001082F01AtanPositive.hi) = q11EdgeS001G001082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G001082F01 : EV := ⟨⟨((839332298963 : Rat) / 549755813888), ((1678664597931 : Rat) / 1099511627776)⟩, ⟨((748837355689 : Rat) / 549755813888), ((1497674711379 : Rat) / 1099511627776)⟩, ⟨((853297638425 : Rat) / 549755813888), ((426648819213 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G001082F01AtU_exact : edge q11EdgeS001G001082F01U q11EdgeS001G001082Y = q11EdgeS001G001082F01 := by
  refine q11Edge082_exact q11EdgeS001G001082F01U q11EdgeS001G001082Y q11EdgeS001G001082F01LogArgument q11EdgeS001G001082F01AtanArgument q11EdgeS001G001082F01LogValue q11EdgeS001G001082F01AtanValue q11EdgeS001G001082F01
    q11EdgeS001G001082F01LogArgument_exact q11EdgeS001G001082F01AtanArgument_exact q11EdgeS001G001082F01LogValue_exact q11EdgeS001G001082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F01U = N3.frac (781553696259123491509) (200202768009426205000) := rfl
  have hBridge5 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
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
  have hInt17 : 0 < (200202768009426205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200202768009426204999 rfl
  have hInt18 : (0 : Int) * 200202768009426205000 ≤ (781553696259123491509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 781553696259123491509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G001082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40040553601885241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40040553601885240 rfl
  have hInt22 : (0 : Int) * 40040553601885241 ≤ (2916622318000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2916622318000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G001082F01LogValue.lo = N3.frac (748837355689) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G001082F01LogValue.hi = N3.frac (1497674711379) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (748837355689 : Int) * (549755813888 : Int) = (748837355689 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F01LogValue.lo) = N3.frac (748837355689) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1497674711379 : Int) * (1099511627776 : Int) = (1497674711379 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F01LogValue.hi) = N3.frac (1497674711379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G001082F01AtanValue.lo = N3.frac (853297638425) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G001082F01AtanValue.hi = N3.frac (426648819213) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((748837355689 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (199081541801 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F01LogValue.lo) - (1 : Rat)) = N3.frac (199081541801) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110062635669652552985650135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (781553696259123491509 : Int) * (199081541801 : Int) * (110062635669652552985650135040000 : Int) = (155592914851536750702470052067709 : Int) * 200202768009426205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F01LogValue.lo) - (1 : Rat))) = N3.frac (155592914851536750702470052067709) (110062635669652552985650135040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171972868233832114040078336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2916622318000000 : Int) * (853297638425 : Int) * (171972868233832114040078336 : Int) = (19443335438492573196484375 : Int) * 40040553601885241 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G001082Y * q11EdgeS001G001082F01AtanValue.lo) = N3.frac (19443335438492573196484375) (171972868233832114040078336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110062635669652552985650135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171972868233832114040078336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110062635669652552985650135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((155592914851536750702470052067709 : Int) * 171972868233832114040078336 + (19443335438492573196484375 : Int) * 110062635669652552985650135040000) * (110062635669652552985650135040000 : Int) = (168036649532171997548220052067709 : Int) * 110062635669652552985650135040000 * 171972868233832114040078336 := rfl
  have hBridge57 : ((q11EdgeS001G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F01AtanValue.lo)) = N3.frac (168036649532171997548220052067709) (110062635669652552985650135040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1497674711379 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398163083603 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F01LogValue.hi) - (1 : Rat)) = N3.frac (398163083603) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (781553696259123491509 : Int) * (398163083603 : Int) * (220125271339305105971300270080000 : Int) = (311185829703855055101199227626927 : Int) * 200202768009426205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F01LogValue.hi) - (1 : Rat))) = N3.frac (311185829703855055101199227626927) (220125271339305105971300270080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1622385549375774660755456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2916622318000000 : Int) * (426648819213 : Int) * (1622385549375774660755456 : Int) = (183427692816182634984375 : Int) * 40040553601885241 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G001082Y * q11EdgeS001G001082F01AtanValue.hi) = N3.frac (183427692816182634984375) (1622385549375774660755456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1622385549375774660755456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((311185829703855055101199227626927 : Int) * 1622385549375774660755456 + (183427692816182634984375 : Int) * 220125271339305105971300270080000) * (220125271339305105971300270080000 : Int) = (336073299065154715015879227626927 : Int) * 220125271339305105971300270080000 * 1622385549375774660755456 := rfl
  have hBridge77 : ((q11EdgeS001G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F01AtanValue.hi)) = N3.frac (336073299065154715015879227626927) (220125271339305105971300270080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110062635669652552985650135040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1678664597926 : Int) * 110062635669652552985650135040000 ≤ (168036649532171997548220052067709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70533287273115715780993230045184 rfl
  have hInt80 : (168036649532171997548220052067709 : Int) * 1099511627776 < ((1678664597926 : Int)+1) * 110062635669652552985650135040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39529348396536837204656904994815 rfl
  have hBridge81 : (rdn ((q11EdgeS001G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F01AtanValue.lo))) = N3.frac (1678664597926) 1099511627776 := root129_rdn_cert (1678664597926 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220125271339305105971300270080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1678664597931 : Int)-1) * 220125271339305105971300270080000 < (336073299065154715015879227626927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151961467481949262764526484324351 rfl
  have hInt84 : (336073299065154715015879227626927 : Int) * 1099511627776 ≤ (1678664597931 : Int) * 220125271339305105971300270080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68163803857355843206773785755648 rfl
  have hBridge85 : (rup ((q11EdgeS001G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F01AtanValue.hi))) = N3.frac (1678664597931) 1099511627776 := root129_rup_cert (1678664597931 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G001082F01.g.lo = N3.frac (839332298963) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1678664597926 : Int) * 549755813888 = (839332298963 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F01AtanValue.lo))) = q11EdgeS001G001082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G001082F01.g.hi = N3.frac (1678664597931) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1678664597931 : Int) * 1099511627776 = (1678664597931 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F01AtanValue.hi))) = q11EdgeS001G001082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G001082F01.l.lo = N3.frac (748837355689) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748837355689 : Int) * 549755813888 = (748837355689 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F01LogValue.lo) = q11EdgeS001G001082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G001082F01.l.hi = N3.frac (1497674711379) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1497674711379 : Int) * 1099511627776 = (1497674711379 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F01LogValue.hi) = q11EdgeS001G001082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G001082F01.a.lo = N3.frac (853297638425) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (853297638425 : Int) * 549755813888 = (853297638425 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G001082F01AtanValue.lo = q11EdgeS001G001082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G001082F01.a.hi = N3.frac (426648819213) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (426648819213 : Int) * 274877906944 = (426648819213 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G001082F01AtanValue.hi = q11EdgeS001G001082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G001082F01_exact : edge (q11EdgeS001G001082X + frequencyEdge 1) q11EdgeS001G001082Y = q11EdgeS001G001082F01 := by
  rw [q11EdgeS001G001082F01U_exact]
  exact q11EdgeS001G001082F01AtU_exact

end Li2Lean.P0.Q11Data
end
