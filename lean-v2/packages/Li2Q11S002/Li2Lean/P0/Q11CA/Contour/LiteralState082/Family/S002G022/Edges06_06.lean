/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G022.Coordinates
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
def q11EdgeS002G022082P06U : Rat := ((6996308649361138462089 : Rat) / 5031030560458060805000)
def q11EdgeS002G022082P06LogArgument : Rat := ((49761971527616060830232579604322008090243921 : Rat) / 25311268500262949416796221301077248025000000)
def q11EdgeS002G022082P06AtanArgument : Rat := ((2332102883120379487363 : Rat) / 300672729150000000000)
theorem q11EdgeS002G022082P06U_exact : q11EdgeS002G022082X - pinnedEdge 6 = q11EdgeS002G022082P06U := by
  have hBridge1 : q11EdgeS002G022082X = N3.frac (12027339209819199267089) (5031030560458060805000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027339209819199267089 : Int) * 32 - (32 : Int) * 5031030560458060805000) * (5031030560458060805000 : Int) = (6996308649361138462089 : Int) * 5031030560458060805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G022082X - pinnedEdge 6) = N3.frac (6996308649361138462089) (5031030560458060805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G022082P06U = N3.frac (6996308649361138462089) (5031030560458060805000) := rfl
  have hInt9 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6996308649361138462089 : Int) * 5031030560458060805000 = (6996308649361138462089 : Int) * 5031030560458060805000 := rfl
  have hBridge12 : (q11EdgeS002G022082X - pinnedEdge 6) = q11EdgeS002G022082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G022082P06LogArgument_exact : q11EdgeS002G022082P06U ^ 2 + q11EdgeS002G022082Y ^ 2 = q11EdgeS002G022082P06LogArgument := by
  have hBridge1 : q11EdgeS002G022082P06U = N3.frac (6996308649361138462089) (5031030560458060805000) := rfl
  have hInt2 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6996308649361138462089 : Int) * (6996308649361138462089 : Int) * (25311268500262949416796221301077248025000000 : Int) = (48948334717125477492730079604322008090243921 : Int) * 5031030560458060805000 * 5031030560458060805000 := rfl
  have hBridge6 : (q11EdgeS002G022082P06U * q11EdgeS002G022082P06U) = N3.frac (48948334717125477492730079604322008090243921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P06U ^ 2) = (q11EdgeS002G022082P06U * q11EdgeS002G022082P06U) := pow_two q11EdgeS002G022082P06U
  have hBridge8 : (q11EdgeS002G022082P06U ^ 2) = N3.frac (48948334717125477492730079604322008090243921) (25311268500262949416796221301077248025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt10 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180403637490000000 : Int) * (180403637490000000 : Int) * (1012450740010517976671848852043089921 : Int) = (32545472419623333500100000000000000 : Int) * 1006206112091612161 * 1006206112091612161 := rfl
  have hBridge14 : (q11EdgeS002G022082Y * q11EdgeS002G022082Y) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G022082Y ^ 2) = (q11EdgeS002G022082Y * q11EdgeS002G022082Y) := pow_two q11EdgeS002G022082Y
  have hBridge16 : (q11EdgeS002G022082Y ^ 2) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := hBridge15.trans hBridge14
  have hInt17 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((48948334717125477492730079604322008090243921 : Int) * 1012450740010517976671848852043089921 + (32545472419623333500100000000000000 : Int) * 25311268500262949416796221301077248025000000) * (25311268500262949416796221301077248025000000 : Int) = (49761971527616060830232579604322008090243921 : Int) * 25311268500262949416796221301077248025000000 * 1012450740010517976671848852043089921 := rfl
  have hBridge21 : ((q11EdgeS002G022082P06U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = N3.frac (49761971527616060830232579604322008090243921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G022082P06LogArgument = N3.frac (49761971527616060830232579604322008090243921) (25311268500262949416796221301077248025000000) := rfl
  have hInt23 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49761971527616060830232579604322008090243921 : Int) * 25311268500262949416796221301077248025000000 = (49761971527616060830232579604322008090243921 : Int) * 25311268500262949416796221301077248025000000 := rfl
  have hBridge26 : ((q11EdgeS002G022082P06U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = q11EdgeS002G022082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G022082P06AtanArgument_exact : q11EdgeS002G022082P06U / q11EdgeS002G022082Y = q11EdgeS002G022082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G022082P06U = N3.frac (6996308649361138462089) (5031030560458060805000) := rfl
  have hBridge2 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (300672729150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (180403637490000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6996308649361138462089 : Int) * 1006206112091612161 * (300672729150000000000 : Int) = (2332102883120379487363 : Int) * 5031030560458060805000 * (180403637490000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G022082P06U / q11EdgeS002G022082Y) = N3.frac (2332102883120379487363) (300672729150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G022082P06AtanArgument = N3.frac (2332102883120379487363) (300672729150000000000) := rfl
  have hInt10 : (300672729150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (300672729150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2332102883120379487363 : Int) * 300672729150000000000 = (2332102883120379487363 : Int) * 300672729150000000000 := rfl
  have hBridge13 : (q11EdgeS002G022082P06U / q11EdgeS002G022082Y) = q11EdgeS002G022082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G022082P06LogK : Int := 1
def q11EdgeS002G022082P06LogDown : Rat := ((540410156795 : Rat) / 549755813888)
def q11EdgeS002G022082P06LogUp : Rat := ((1080820313591 : Rat) / 1099511627776)
def q11EdgeS002G022082P06LogY : Rat := ((-9345657093 : Rat) / 1090165970683)
theorem q11EdgeS002G022082P06LogK_exact : logRed q11EdgeS002G022082P06LogArgument = q11EdgeS002G022082P06LogK := by
  have hBridge1 : q11EdgeS002G022082P06LogArgument = N3.frac (49761971527616060830232579604322008090243921) (25311268500262949416796221301077248025000000) := rfl
  have hInt2 : (25311268500262949416796221301077248025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11808764521065669122831583342324168857194481 : Int) * 49761971527616060830232579604322008090243921 + (-23216039285723190517769505988646035289321561 : Int) * 25311268500262949416796221301077248025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G022082P06LogArgument.num = (49761971527616060830232579604322008090243921 : Int) ∧ q11EdgeS002G022082P06LogArgument.den = (25311268500262949416796221301077248025000000 : Nat) := N3.canonical hInt2 (11808764521065669122831583342324168857194481) (-23216039285723190517769505988646035289321561) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49761971527616060830232579604322008090243921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49761971527616060830232579604322008090243921 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49761971527616060830232579604322008090243921 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25311268500262949416796221301077248025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25311268500262949416796221301077248025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25311268500262949416796221301077248025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50622537000525898833592442602154496050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49761971527616060830232579604322008090243921 : Int) * 1 * (50622537000525898833592442602154496050000000 : Int) = (49761971527616060830232579604322008090243921 : Int) * 25311268500262949416796221301077248025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G022082P06LogArgument / pow2z (1 : Int)) = N3.frac (49761971527616060830232579604322008090243921) (50622537000525898833592442602154496050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50622537000525898833592442602154496050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50622537000525898833592442602154496049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49761971527616060830232579604322008090243921 : Int) * 3 ≤ (4 : Int) * 50622537000525898833592442602154496050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53204233419255412843672031595651959929268237 rfl
  have hBridge42 : (q11EdgeS002G022082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50622537000525898833592442602154496050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50622537000525898833592442602154496049999999 rfl
  have hInt45 : (2 : Int) * 50622537000525898833592442602154496050000000 ≤ (49761971527616060830232579604322008090243921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48040840581796384823512853608657032170731763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G022082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G022082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G022082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49761971527616060830232579604322008090243921 : Int) - (Nat.log2 25311268500262949416796221301077248025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G022082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G022082P06LogDown_exact : rdn (q11EdgeS002G022082P06LogArgument / pow2z q11EdgeS002G022082P06LogK) = q11EdgeS002G022082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G022082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G022082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P06LogArgument = N3.frac (49761971527616060830232579604322008090243921) (25311268500262949416796221301077248025000000) := rfl
  have hInt10 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50622537000525898833592442602154496050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49761971527616060830232579604322008090243921 : Int) * 1 * (50622537000525898833592442602154496050000000 : Int) = (49761971527616060830232579604322008090243921 : Int) * 25311268500262949416796221301077248025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P06LogArgument / pow2z q11EdgeS002G022082P06LogK) = N3.frac (49761971527616060830232579604322008090243921) (50622537000525898833592442602154496050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50622537000525898833592442602154496050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1080820313590 : Int) * 50622537000525898833592442602154496050000000 ≤ (49761971527616060830232579604322008090243921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42320407970058553900891089775718364098749696 rfl
  have hInt18 : (49761971527616060830232579604322008090243921 : Int) * 1099511627776 < ((1080820313590 : Int)+1) * 50622537000525898833592442602154496050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8302129030467344932701352826436131951250303 rfl
  have hBridge19 : (rdn (q11EdgeS002G022082P06LogArgument / pow2z q11EdgeS002G022082P06LogK)) = N3.frac (1080820313590) 1099511627776 := root129_rdn_cert (1080820313590 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082P06LogDown = N3.frac (540410156795) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1080820313590 : Int) * 549755813888 = (540410156795 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G022082P06LogArgument / pow2z q11EdgeS002G022082P06LogK)) = q11EdgeS002G022082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082P06LogUp_exact : rup (q11EdgeS002G022082P06LogArgument / pow2z q11EdgeS002G022082P06LogK) = q11EdgeS002G022082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G022082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G022082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P06LogArgument = N3.frac (49761971527616060830232579604322008090243921) (25311268500262949416796221301077248025000000) := rfl
  have hInt10 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50622537000525898833592442602154496050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49761971527616060830232579604322008090243921 : Int) * 1 * (50622537000525898833592442602154496050000000 : Int) = (49761971527616060830232579604322008090243921 : Int) * 25311268500262949416796221301077248025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P06LogArgument / pow2z q11EdgeS002G022082P06LogK) = N3.frac (49761971527616060830232579604322008090243921) (50622537000525898833592442602154496050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50622537000525898833592442602154496050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1080820313591 : Int)-1) * 50622537000525898833592442602154496050000000 < (49761971527616060830232579604322008090243921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42320407970058553900891089775718364098749695 rfl
  have hInt18 : (49761971527616060830232579604322008090243921 : Int) * 1099511627776 ≤ (1080820313591 : Int) * 50622537000525898833592442602154496050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8302129030467344932701352826436131951250304 rfl
  have hBridge19 : (rup (q11EdgeS002G022082P06LogArgument / pow2z q11EdgeS002G022082P06LogK)) = N3.frac (1080820313591) 1099511627776 := root129_rup_cert (1080820313591 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082P06LogUp = N3.frac (1080820313591) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1080820313591 : Int) * 1099511627776 = (1080820313591 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G022082P06LogArgument / pow2z q11EdgeS002G022082P06LogK)) = q11EdgeS002G022082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082P06LogY_exact : logCoordinate q11EdgeS002G022082P06LogDown = q11EdgeS002G022082P06LogY := by
  have hBridge1 : q11EdgeS002G022082P06LogDown = N3.frac (540410156795) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((540410156795 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-9345657093 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G022082P06LogDown - (1 : Rat)) = N3.frac (-9345657093) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((540410156795 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1090165970683 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G022082P06LogDown + (1 : Rat)) = N3.frac (1090165970683) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-9345657093 : Int) * 549755813888 * (1090165970683 : Int) = (-9345657093 : Int) * 549755813888 * (1090165970683 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G022082P06LogDown - (1 : Rat)) / (q11EdgeS002G022082P06LogDown + (1 : Rat))) = N3.frac (-9345657093) (1090165970683) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G022082P06LogDown = ((q11EdgeS002G022082P06LogDown - (1 : Rat)) / (q11EdgeS002G022082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G022082P06LogDown = N3.frac (-9345657093) (1090165970683) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G022082P06LogY = N3.frac (-9345657093) (1090165970683) := rfl
  have hInt23 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-9345657093 : Int) * 1090165970683 = (-9345657093 : Int) * 1090165970683 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G022082P06LogDown = q11EdgeS002G022082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G022082P06LogH0 : Rat := ((912846140330072432179903845391433502351903093043101673998335643344173618078611221450686039397513586354445226360186794362028 : Rat) / 912823777885281994537109308484988681210561677657320619548556211577951079528793639960708490482877408113300536781731255007865)
def q11EdgeS002G022082P06LogH1 : Rat := ((768105459601272220550997080025176243556463544751104126910975112740844646220166812143917862260652161 : Rat) / 2304214769974900417570093314403063796823145127654262570932905342305044931265375542690072160213880355)
def q11EdgeS002G022082P06LogH2 : Rat := ((129261518198039264254782293168081488316771004121157614986020424651843053408 : Rat) / 646273663815991372622546814937189796276176696013495473339361603159954045065)
def q11EdgeS002G022082P06LogH3 : Rat := ((15537745227097782290947760839142432786571839187271 : Rat) / 108757999640813344065929672052487365024938899128317)
def q11EdgeS002G022082P06LogH4 : Rat := ((13073866351745783241247220 : Rat) / 117657722519885553933162411)
def q11EdgeS002G022082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082P06LogP1 : Rat := ((87341306499941210649 : Rat) / 1188461843635207615486489)
def q11EdgeS002G022082P06LogP2 : Rat := ((7628503821116672772550749293187791001201 : Rat) / 1412441553776796676180904831850485260064141547121)
def q11EdgeS002G022082P06LogP3 : Rat := ((666283490376124014098815311533395586728328190152415752989449 : Rat) / 1678632893028549019798822895940752717600458950684403826855484683532348169)
def q11EdgeS002G022082P06LogP4 : Rat := ((58194070548791677423433722334846904724152333547322403369665691261918073983442401 : Rat) / 1994991142835411616943803735413908049197528249051309585223294668662376563866126010987075463388641)
def q11EdgeS002G022082P06LogP5 : Rat := ((5082746152281215910849643348333834115360907062833826537312221331159695418601264136252249936499328249 : Rat) / 2370970851650083102693790411649321249897562799109923687139107043059613193581282181716125949306175086008572822809691571449)
def q11EdgeS002G022082P06LogP6 : Rat := ((443933689547790541714605015249621945398863328854000275306225092597681795226271577640848281372043520293960731780305323601 : Rat) / 2817808389557396096395239758146800963592354016527535170283452730484734277594942637773735674754602772597714748904055707013831086488585427037652561)
theorem q11EdgeS002G022082P06LogH6_exact : hsum (q11EdgeS002G022082P06LogY ^ 2) 6 0 = q11EdgeS002G022082P06LogH6 := by
  have hBridge1 : q11EdgeS002G022082P06LogY = N3.frac (-9345657093) (1090165970683) := rfl
  have hInt2 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9345657093 : Int) * (-9345657093 : Int) * (1188461843635207615486489 : Int) = (87341306499941210649 : Int) * 1090165970683 * 1090165970683 := rfl
  have hBridge6 : (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) = N3.frac (87341306499941210649) (1188461843635207615486489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P06LogY ^ 2) = (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) := pow_two q11EdgeS002G022082P06LogY
  have hBridge8 : (q11EdgeS002G022082P06LogY ^ 2) = N3.frac (87341306499941210649) (1188461843635207615486489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G022082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G022082P06LogH5_exact : hsum (q11EdgeS002G022082P06LogY ^ 2) 5 1 = q11EdgeS002G022082P06LogH5 := by
  have hBridge1 : q11EdgeS002G022082P06LogY = N3.frac (-9345657093) (1090165970683) := rfl
  have hInt2 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9345657093 : Int) * (-9345657093 : Int) * (1188461843635207615486489 : Int) = (87341306499941210649 : Int) * 1090165970683 * 1090165970683 := rfl
  have hBridge6 : (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) = N3.frac (87341306499941210649) (1188461843635207615486489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P06LogY ^ 2) = (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) := pow_two q11EdgeS002G022082P06LogY
  have hBridge8 : (q11EdgeS002G022082P06LogY ^ 2) = N3.frac (87341306499941210649) (1188461843635207615486489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87341306499941210649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1188461843635207615486489 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G022082P06LogY ^ 2) * q11EdgeS002G022082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082P06LogY ^ 2) * q11EdgeS002G022082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082P06LogY ^ 2) * q11EdgeS002G022082P06LogH6)) = q11EdgeS002G022082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P06LogY ^ 2) 5 0 q11EdgeS002G022082P06LogH6 q11EdgeS002G022082P06LogH5 q11EdgeS002G022082P06LogH6_exact hBridge32
theorem q11EdgeS002G022082P06LogH4_exact : hsum (q11EdgeS002G022082P06LogY ^ 2) 4 2 = q11EdgeS002G022082P06LogH4 := by
  have hBridge1 : q11EdgeS002G022082P06LogY = N3.frac (-9345657093) (1090165970683) := rfl
  have hInt2 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9345657093 : Int) * (-9345657093 : Int) * (1188461843635207615486489 : Int) = (87341306499941210649 : Int) * 1090165970683 * 1090165970683 := rfl
  have hBridge6 : (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) = N3.frac (87341306499941210649) (1188461843635207615486489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P06LogY ^ 2) = (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) := pow_two q11EdgeS002G022082P06LogY
  have hBridge8 : (q11EdgeS002G022082P06LogY ^ 2) = N3.frac (87341306499941210649) (1188461843635207615486489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P06LogH4 = N3.frac (13073866351745783241247220) (117657722519885553933162411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13073080279987283770351379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87341306499941210649 : Int) * (1 : Int) * (13073080279987283770351379 : Int) = (87341306499941210649 : Int) * 1188461843635207615486489 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G022082P06LogY ^ 2) * q11EdgeS002G022082P06LogH5) = N3.frac (87341306499941210649) (13073080279987283770351379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13073080279987283770351379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (117657722519885553933162411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13073080279987283770351379 + (87341306499941210649 : Int) * 9) * (117657722519885553933162411 : Int) = (13073866351745783241247220 : Int) * 9 * 13073080279987283770351379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082P06LogY ^ 2) * q11EdgeS002G022082P06LogH5)) = N3.frac (13073866351745783241247220) (117657722519885553933162411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (117657722519885553933162411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (117657722519885553933162411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13073866351745783241247220 : Int) * 117657722519885553933162411 = (13073866351745783241247220 : Int) * 117657722519885553933162411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082P06LogY ^ 2) * q11EdgeS002G022082P06LogH5)) = q11EdgeS002G022082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P06LogY ^ 2) 4 1 q11EdgeS002G022082P06LogH5 q11EdgeS002G022082P06LogH4 q11EdgeS002G022082P06LogH5_exact hBridge32
theorem q11EdgeS002G022082P06LogH3_exact : hsum (q11EdgeS002G022082P06LogY ^ 2) 3 3 = q11EdgeS002G022082P06LogH3 := by
  have hBridge1 : q11EdgeS002G022082P06LogY = N3.frac (-9345657093) (1090165970683) := rfl
  have hInt2 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9345657093 : Int) * (-9345657093 : Int) * (1188461843635207615486489 : Int) = (87341306499941210649 : Int) * 1090165970683 * 1090165970683 := rfl
  have hBridge6 : (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) = N3.frac (87341306499941210649) (1188461843635207615486489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P06LogY ^ 2) = (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) := pow_two q11EdgeS002G022082P06LogY
  have hBridge8 : (q11EdgeS002G022082P06LogY ^ 2) = N3.frac (87341306499941210649) (1188461843635207615486489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P06LogH3 = N3.frac (15537745227097782290947760839142432786571839187271) (108757999640813344065929672052487365024938899128317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P06LogH4 = N3.frac (13073866351745783241247220) (117657722519885553933162411) := rfl
  have hInt19 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117657722519885553933162411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15536857091544763437989953150355337860705557018331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87341306499941210649 : Int) * (13073866351745783241247220 : Int) * (15536857091544763437989953150355337860705557018331 : Int) = (126876507574121851115384112442132266611738420 : Int) * 1188461843635207615486489 * 117657722519885553933162411 := rfl
  have hBridge23 : ((q11EdgeS002G022082P06LogY ^ 2) * q11EdgeS002G022082P06LogH4) = N3.frac (126876507574121851115384112442132266611738420) (15536857091544763437989953150355337860705557018331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15536857091544763437989953150355337860705557018331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108757999640813344065929672052487365024938899128317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15536857091544763437989953150355337860705557018331 + (126876507574121851115384112442132266611738420 : Int) * 7) * (108757999640813344065929672052487365024938899128317 : Int) = (15537745227097782290947760839142432786571839187271 : Int) * 7 * 15536857091544763437989953150355337860705557018331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082P06LogY ^ 2) * q11EdgeS002G022082P06LogH4)) = N3.frac (15537745227097782290947760839142432786571839187271) (108757999640813344065929672052487365024938899128317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108757999640813344065929672052487365024938899128317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108757999640813344065929672052487365024938899128317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15537745227097782290947760839142432786571839187271 : Int) * 108757999640813344065929672052487365024938899128317 = (15537745227097782290947760839142432786571839187271 : Int) * 108757999640813344065929672052487365024938899128317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082P06LogY ^ 2) * q11EdgeS002G022082P06LogH4)) = q11EdgeS002G022082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P06LogY ^ 2) 3 2 q11EdgeS002G022082P06LogH4 q11EdgeS002G022082P06LogH3 q11EdgeS002G022082P06LogH4_exact hBridge32
theorem q11EdgeS002G022082P06LogH2_exact : hsum (q11EdgeS002G022082P06LogY ^ 2) 2 4 = q11EdgeS002G022082P06LogH2 := by
  have hBridge1 : q11EdgeS002G022082P06LogY = N3.frac (-9345657093) (1090165970683) := rfl
  have hInt2 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9345657093 : Int) * (-9345657093 : Int) * (1188461843635207615486489 : Int) = (87341306499941210649 : Int) * 1090165970683 * 1090165970683 := rfl
  have hBridge6 : (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) = N3.frac (87341306499941210649) (1188461843635207615486489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P06LogY ^ 2) = (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) := pow_two q11EdgeS002G022082P06LogY
  have hBridge8 : (q11EdgeS002G022082P06LogY ^ 2) = N3.frac (87341306499941210649) (1188461843635207615486489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P06LogH2 = N3.frac (129261518198039264254782293168081488316771004121157614986020424651843053408) (646273663815991372622546814937189796276176696013495473339361603159954045065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P06LogH3 = N3.frac (15537745227097782290947760839142432786571839187271) (108757999640813344065929672052487365024938899128317) := rfl
  have hInt19 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108757999640813344065929672052487365024938899128317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129254732763198274524509362987437959255235339202699094667872320631990809013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87341306499941210649 : Int) * (15537745227097782290947760839142432786571839187271 : Int) * (129254732763198274524509362987437959255235339202699094667872320631990809013 : Int) = (1357086968197946054586036128705812307132983691704063629620803970448879 : Int) * 1188461843635207615486489 * 108757999640813344065929672052487365024938899128317 := rfl
  have hBridge23 : ((q11EdgeS002G022082P06LogY ^ 2) * q11EdgeS002G022082P06LogH3) = N3.frac (1357086968197946054586036128705812307132983691704063629620803970448879) (129254732763198274524509362987437959255235339202699094667872320631990809013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129254732763198274524509362987437959255235339202699094667872320631990809013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (646273663815991372622546814937189796276176696013495473339361603159954045065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129254732763198274524509362987437959255235339202699094667872320631990809013 + (1357086968197946054586036128705812307132983691704063629620803970448879 : Int) * 5) * (646273663815991372622546814937189796276176696013495473339361603159954045065 : Int) = (129261518198039264254782293168081488316771004121157614986020424651843053408 : Int) * 5 * 129254732763198274524509362987437959255235339202699094667872320631990809013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082P06LogY ^ 2) * q11EdgeS002G022082P06LogH3)) = N3.frac (129261518198039264254782293168081488316771004121157614986020424651843053408) (646273663815991372622546814937189796276176696013495473339361603159954045065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (646273663815991372622546814937189796276176696013495473339361603159954045065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (646273663815991372622546814937189796276176696013495473339361603159954045065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129261518198039264254782293168081488316771004121157614986020424651843053408 : Int) * 646273663815991372622546814937189796276176696013495473339361603159954045065 = (129261518198039264254782293168081488316771004121157614986020424651843053408 : Int) * 646273663815991372622546814937189796276176696013495473339361603159954045065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082P06LogY ^ 2) * q11EdgeS002G022082P06LogH3)) = q11EdgeS002G022082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P06LogY ^ 2) 2 3 q11EdgeS002G022082P06LogH3 q11EdgeS002G022082P06LogH2 q11EdgeS002G022082P06LogH3_exact hBridge32
theorem q11EdgeS002G022082P06LogH1_exact : hsum (q11EdgeS002G022082P06LogY ^ 2) 1 5 = q11EdgeS002G022082P06LogH1 := by
  have hBridge1 : q11EdgeS002G022082P06LogY = N3.frac (-9345657093) (1090165970683) := rfl
  have hInt2 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9345657093 : Int) * (-9345657093 : Int) * (1188461843635207615486489 : Int) = (87341306499941210649 : Int) * 1090165970683 * 1090165970683 := rfl
  have hBridge6 : (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) = N3.frac (87341306499941210649) (1188461843635207615486489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P06LogY ^ 2) = (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) := pow_two q11EdgeS002G022082P06LogY
  have hBridge8 : (q11EdgeS002G022082P06LogY ^ 2) = N3.frac (87341306499941210649) (1188461843635207615486489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P06LogH1 = N3.frac (768105459601272220550997080025176243556463544751104126910975112740844646220166812143917862260652161) (2304214769974900417570093314403063796823145127654262570932905342305044931265375542690072160213880355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P06LogH2 = N3.frac (129261518198039264254782293168081488316771004121157614986020424651843053408) (646273663815991372622546814937189796276176696013495473339361603159954045065) := rfl
  have hInt19 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (646273663815991372622546814937189796276176696013495473339361603159954045065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (768071589991633472523364438134354598941048375884754190310968447435014977088458514230024053404626785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87341306499941210649 : Int) * (129261518198039264254782293168081488316771004121157614986020424651843053408 : Int) * (768071589991633472523364438134354598941048375884754190310968447435014977088458514230024053404626785 : Int) = (11289869879582675877547296940548205138389622116645533335555101943223043902765971297936285341792 : Int) * 1188461843635207615486489 * 646273663815991372622546814937189796276176696013495473339361603159954045065 := rfl
  have hBridge23 : ((q11EdgeS002G022082P06LogY ^ 2) * q11EdgeS002G022082P06LogH2) = N3.frac (11289869879582675877547296940548205138389622116645533335555101943223043902765971297936285341792) (768071589991633472523364438134354598941048375884754190310968447435014977088458514230024053404626785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (768071589991633472523364438134354598941048375884754190310968447435014977088458514230024053404626785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2304214769974900417570093314403063796823145127654262570932905342305044931265375542690072160213880355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 768071589991633472523364438134354598941048375884754190310968447435014977088458514230024053404626785 + (11289869879582675877547296940548205138389622116645533335555101943223043902765971297936285341792 : Int) * 3) * (2304214769974900417570093314403063796823145127654262570932905342305044931265375542690072160213880355 : Int) = (768105459601272220550997080025176243556463544751104126910975112740844646220166812143917862260652161 : Int) * 3 * 768071589991633472523364438134354598941048375884754190310968447435014977088458514230024053404626785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082P06LogY ^ 2) * q11EdgeS002G022082P06LogH2)) = N3.frac (768105459601272220550997080025176243556463544751104126910975112740844646220166812143917862260652161) (2304214769974900417570093314403063796823145127654262570932905342305044931265375542690072160213880355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2304214769974900417570093314403063796823145127654262570932905342305044931265375542690072160213880355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2304214769974900417570093314403063796823145127654262570932905342305044931265375542690072160213880355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (768105459601272220550997080025176243556463544751104126910975112740844646220166812143917862260652161 : Int) * 2304214769974900417570093314403063796823145127654262570932905342305044931265375542690072160213880355 = (768105459601272220550997080025176243556463544751104126910975112740844646220166812143917862260652161 : Int) * 2304214769974900417570093314403063796823145127654262570932905342305044931265375542690072160213880355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082P06LogY ^ 2) * q11EdgeS002G022082P06LogH2)) = q11EdgeS002G022082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P06LogY ^ 2) 1 4 q11EdgeS002G022082P06LogH2 q11EdgeS002G022082P06LogH1 q11EdgeS002G022082P06LogH2_exact hBridge32
theorem q11EdgeS002G022082P06LogH0_exact : hsum (q11EdgeS002G022082P06LogY ^ 2) 0 6 = q11EdgeS002G022082P06LogH0 := by
  have hBridge1 : q11EdgeS002G022082P06LogY = N3.frac (-9345657093) (1090165970683) := rfl
  have hInt2 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9345657093 : Int) * (-9345657093 : Int) * (1188461843635207615486489 : Int) = (87341306499941210649 : Int) * 1090165970683 * 1090165970683 := rfl
  have hBridge6 : (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) = N3.frac (87341306499941210649) (1188461843635207615486489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P06LogY ^ 2) = (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) := pow_two q11EdgeS002G022082P06LogY
  have hBridge8 : (q11EdgeS002G022082P06LogY ^ 2) = N3.frac (87341306499941210649) (1188461843635207615486489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P06LogH0 = N3.frac (912846140330072432179903845391433502351903093043101673998335643344173618078611221450686039397513586354445226360186794362028) (912823777885281994537109308484988681210561677657320619548556211577951079528793639960708490482877408113300536781731255007865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P06LogH1 = N3.frac (768105459601272220550997080025176243556463544751104126910975112740844646220166812143917862260652161) (2304214769974900417570093314403063796823145127654262570932905342305044931265375542690072160213880355) := rfl
  have hInt19 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2304214769974900417570093314403063796823145127654262570932905342305044931265375542690072160213880355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (912823777885281994537109308484988681210561677657320619548556211577951079528793639960708490482877408113300536781731255007865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87341306499941210649 : Int) * (768105459601272220550997080025176243556463544751104126910975112740844646220166812143917862260652161 : Int) * (912823777885281994537109308484988681210561677657320619548556211577951079528793639960708490482877408113300536781731255007865 : Int) = (22362444790437642794536906444821141341415385781054449779431766222538549817581489977548914636178241144689578455539354163 : Int) * 1188461843635207615486489 * 2304214769974900417570093314403063796823145127654262570932905342305044931265375542690072160213880355 := rfl
  have hBridge23 : ((q11EdgeS002G022082P06LogY ^ 2) * q11EdgeS002G022082P06LogH1) = N3.frac (22362444790437642794536906444821141341415385781054449779431766222538549817581489977548914636178241144689578455539354163) (912823777885281994537109308484988681210561677657320619548556211577951079528793639960708490482877408113300536781731255007865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (912823777885281994537109308484988681210561677657320619548556211577951079528793639960708490482877408113300536781731255007865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (912823777885281994537109308484988681210561677657320619548556211577951079528793639960708490482877408113300536781731255007865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 912823777885281994537109308484988681210561677657320619548556211577951079528793639960708490482877408113300536781731255007865 + (22362444790437642794536906444821141341415385781054449779431766222538549817581489977548914636178241144689578455539354163 : Int) * 1) * (912823777885281994537109308484988681210561677657320619548556211577951079528793639960708490482877408113300536781731255007865 : Int) = (912846140330072432179903845391433502351903093043101673998335643344173618078611221450686039397513586354445226360186794362028 : Int) * 1 * 912823777885281994537109308484988681210561677657320619548556211577951079528793639960708490482877408113300536781731255007865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082P06LogY ^ 2) * q11EdgeS002G022082P06LogH1)) = N3.frac (912846140330072432179903845391433502351903093043101673998335643344173618078611221450686039397513586354445226360186794362028) (912823777885281994537109308484988681210561677657320619548556211577951079528793639960708490482877408113300536781731255007865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (912823777885281994537109308484988681210561677657320619548556211577951079528793639960708490482877408113300536781731255007865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (912823777885281994537109308484988681210561677657320619548556211577951079528793639960708490482877408113300536781731255007865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (912846140330072432179903845391433502351903093043101673998335643344173618078611221450686039397513586354445226360186794362028 : Int) * 912823777885281994537109308484988681210561677657320619548556211577951079528793639960708490482877408113300536781731255007865 = (912846140330072432179903845391433502351903093043101673998335643344173618078611221450686039397513586354445226360186794362028 : Int) * 912823777885281994537109308484988681210561677657320619548556211577951079528793639960708490482877408113300536781731255007865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082P06LogY ^ 2) * q11EdgeS002G022082P06LogH1)) = q11EdgeS002G022082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P06LogY ^ 2) 0 5 q11EdgeS002G022082P06LogH1 q11EdgeS002G022082P06LogH0 q11EdgeS002G022082P06LogH1_exact hBridge32
theorem q11EdgeS002G022082P06LogP0_exact : (q11EdgeS002G022082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G022082P06LogP0 := by
  have hBridge1 : q11EdgeS002G022082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G022082P06LogP1_exact : (q11EdgeS002G022082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G022082P06LogP1 := by
  have hBridge1 : q11EdgeS002G022082P06LogP1 = N3.frac (87341306499941210649) (1188461843635207615486489) := rfl
  have hBridge2 : q11EdgeS002G022082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082P06LogY = N3.frac (-9345657093) (1090165970683) := rfl
  have hInt4 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9345657093 : Int) * (-9345657093 : Int) * (1188461843635207615486489 : Int) = (87341306499941210649 : Int) * 1090165970683 * 1090165970683 := rfl
  have hBridge8 : (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) = N3.frac (87341306499941210649) (1188461843635207615486489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P06LogY ^ 2) = (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) := pow_two q11EdgeS002G022082P06LogY
  have hBridge10 : (q11EdgeS002G022082P06LogY ^ 2) = N3.frac (87341306499941210649) (1188461843635207615486489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (87341306499941210649 : Int) * (1188461843635207615486489 : Int) = (87341306499941210649 : Int) * 1 * 1188461843635207615486489 := rfl
  have hBridge15 : (q11EdgeS002G022082P06LogP0 * (q11EdgeS002G022082P06LogY ^ 2)) = N3.frac (87341306499941210649) (1188461843635207615486489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87341306499941210649 : Int) * 1188461843635207615486489 = (87341306499941210649 : Int) * 1188461843635207615486489 := rfl
  have hBridge19 : (q11EdgeS002G022082P06LogP0 * (q11EdgeS002G022082P06LogY ^ 2)) = q11EdgeS002G022082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P06LogY ^ 2) 0 q11EdgeS002G022082P06LogP0 q11EdgeS002G022082P06LogP1 q11EdgeS002G022082P06LogP0_exact hBridge19
theorem q11EdgeS002G022082P06LogP2_exact : (q11EdgeS002G022082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G022082P06LogP2 := by
  have hBridge1 : q11EdgeS002G022082P06LogP2 = N3.frac (7628503821116672772550749293187791001201) (1412441553776796676180904831850485260064141547121) := rfl
  have hBridge2 : q11EdgeS002G022082P06LogP1 = N3.frac (87341306499941210649) (1188461843635207615486489) := rfl
  have hBridge3 : q11EdgeS002G022082P06LogY = N3.frac (-9345657093) (1090165970683) := rfl
  have hInt4 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9345657093 : Int) * (-9345657093 : Int) * (1188461843635207615486489 : Int) = (87341306499941210649 : Int) * 1090165970683 * 1090165970683 := rfl
  have hBridge8 : (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) = N3.frac (87341306499941210649) (1188461843635207615486489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P06LogY ^ 2) = (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) := pow_two q11EdgeS002G022082P06LogY
  have hBridge10 : (q11EdgeS002G022082P06LogY ^ 2) = N3.frac (87341306499941210649) (1188461843635207615486489) := hBridge9.trans hBridge8
  have hInt11 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1412441553776796676180904831850485260064141547121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87341306499941210649 : Int) * (87341306499941210649 : Int) * (1412441553776796676180904831850485260064141547121 : Int) = (7628503821116672772550749293187791001201 : Int) * 1188461843635207615486489 * 1188461843635207615486489 := rfl
  have hBridge15 : (q11EdgeS002G022082P06LogP1 * (q11EdgeS002G022082P06LogY ^ 2)) = N3.frac (7628503821116672772550749293187791001201) (1412441553776796676180904831850485260064141547121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1412441553776796676180904831850485260064141547121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1412441553776796676180904831850485260064141547121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7628503821116672772550749293187791001201 : Int) * 1412441553776796676180904831850485260064141547121 = (7628503821116672772550749293187791001201 : Int) * 1412441553776796676180904831850485260064141547121 := rfl
  have hBridge19 : (q11EdgeS002G022082P06LogP1 * (q11EdgeS002G022082P06LogY ^ 2)) = q11EdgeS002G022082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P06LogY ^ 2) 1 q11EdgeS002G022082P06LogP1 q11EdgeS002G022082P06LogP2 q11EdgeS002G022082P06LogP1_exact hBridge19
theorem q11EdgeS002G022082P06LogP3_exact : (q11EdgeS002G022082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G022082P06LogP3 := by
  have hBridge1 : q11EdgeS002G022082P06LogP3 = N3.frac (666283490376124014098815311533395586728328190152415752989449) (1678632893028549019798822895940752717600458950684403826855484683532348169) := rfl
  have hBridge2 : q11EdgeS002G022082P06LogP2 = N3.frac (7628503821116672772550749293187791001201) (1412441553776796676180904831850485260064141547121) := rfl
  have hBridge3 : q11EdgeS002G022082P06LogY = N3.frac (-9345657093) (1090165970683) := rfl
  have hInt4 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9345657093 : Int) * (-9345657093 : Int) * (1188461843635207615486489 : Int) = (87341306499941210649 : Int) * 1090165970683 * 1090165970683 := rfl
  have hBridge8 : (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) = N3.frac (87341306499941210649) (1188461843635207615486489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P06LogY ^ 2) = (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) := pow_two q11EdgeS002G022082P06LogY
  have hBridge10 : (q11EdgeS002G022082P06LogY ^ 2) = N3.frac (87341306499941210649) (1188461843635207615486489) := hBridge9.trans hBridge8
  have hInt11 : (1412441553776796676180904831850485260064141547121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1678632893028549019798822895940752717600458950684403826855484683532348169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7628503821116672772550749293187791001201 : Int) * (87341306499941210649 : Int) * (1678632893028549019798822895940752717600458950684403826855484683532348169 : Int) = (666283490376124014098815311533395586728328190152415752989449 : Int) * 1412441553776796676180904831850485260064141547121 * 1188461843635207615486489 := rfl
  have hBridge15 : (q11EdgeS002G022082P06LogP2 * (q11EdgeS002G022082P06LogY ^ 2)) = N3.frac (666283490376124014098815311533395586728328190152415752989449) (1678632893028549019798822895940752717600458950684403826855484683532348169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1678632893028549019798822895940752717600458950684403826855484683532348169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1678632893028549019798822895940752717600458950684403826855484683532348169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (666283490376124014098815311533395586728328190152415752989449 : Int) * 1678632893028549019798822895940752717600458950684403826855484683532348169 = (666283490376124014098815311533395586728328190152415752989449 : Int) * 1678632893028549019798822895940752717600458950684403826855484683532348169 := rfl
  have hBridge19 : (q11EdgeS002G022082P06LogP2 * (q11EdgeS002G022082P06LogY ^ 2)) = q11EdgeS002G022082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P06LogY ^ 2) 2 q11EdgeS002G022082P06LogP2 q11EdgeS002G022082P06LogP3 q11EdgeS002G022082P06LogP2_exact hBridge19
theorem q11EdgeS002G022082P06LogP4_exact : (q11EdgeS002G022082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G022082P06LogP4 := by
  have hBridge1 : q11EdgeS002G022082P06LogP4 = N3.frac (58194070548791677423433722334846904724152333547322403369665691261918073983442401) (1994991142835411616943803735413908049197528249051309585223294668662376563866126010987075463388641) := rfl
  have hBridge2 : q11EdgeS002G022082P06LogP3 = N3.frac (666283490376124014098815311533395586728328190152415752989449) (1678632893028549019798822895940752717600458950684403826855484683532348169) := rfl
  have hBridge3 : q11EdgeS002G022082P06LogY = N3.frac (-9345657093) (1090165970683) := rfl
  have hInt4 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9345657093 : Int) * (-9345657093 : Int) * (1188461843635207615486489 : Int) = (87341306499941210649 : Int) * 1090165970683 * 1090165970683 := rfl
  have hBridge8 : (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) = N3.frac (87341306499941210649) (1188461843635207615486489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P06LogY ^ 2) = (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) := pow_two q11EdgeS002G022082P06LogY
  have hBridge10 : (q11EdgeS002G022082P06LogY ^ 2) = N3.frac (87341306499941210649) (1188461843635207615486489) := hBridge9.trans hBridge8
  have hInt11 : (1678632893028549019798822895940752717600458950684403826855484683532348169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1994991142835411616943803735413908049197528249051309585223294668662376563866126010987075463388641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (666283490376124014098815311533395586728328190152415752989449 : Int) * (87341306499941210649 : Int) * (1994991142835411616943803735413908049197528249051309585223294668662376563866126010987075463388641 : Int) = (58194070548791677423433722334846904724152333547322403369665691261918073983442401 : Int) * 1678632893028549019798822895940752717600458950684403826855484683532348169 * 1188461843635207615486489 := rfl
  have hBridge15 : (q11EdgeS002G022082P06LogP3 * (q11EdgeS002G022082P06LogY ^ 2)) = N3.frac (58194070548791677423433722334846904724152333547322403369665691261918073983442401) (1994991142835411616943803735413908049197528249051309585223294668662376563866126010987075463388641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1994991142835411616943803735413908049197528249051309585223294668662376563866126010987075463388641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1994991142835411616943803735413908049197528249051309585223294668662376563866126010987075463388641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58194070548791677423433722334846904724152333547322403369665691261918073983442401 : Int) * 1994991142835411616943803735413908049197528249051309585223294668662376563866126010987075463388641 = (58194070548791677423433722334846904724152333547322403369665691261918073983442401 : Int) * 1994991142835411616943803735413908049197528249051309585223294668662376563866126010987075463388641 := rfl
  have hBridge19 : (q11EdgeS002G022082P06LogP3 * (q11EdgeS002G022082P06LogY ^ 2)) = q11EdgeS002G022082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P06LogY ^ 2) 3 q11EdgeS002G022082P06LogP3 q11EdgeS002G022082P06LogP4 q11EdgeS002G022082P06LogP3_exact hBridge19
theorem q11EdgeS002G022082P06LogP5_exact : (q11EdgeS002G022082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G022082P06LogP5 := by
  have hBridge1 : q11EdgeS002G022082P06LogP5 = N3.frac (5082746152281215910849643348333834115360907062833826537312221331159695418601264136252249936499328249) (2370970851650083102693790411649321249897562799109923687139107043059613193581282181716125949306175086008572822809691571449) := rfl
  have hBridge2 : q11EdgeS002G022082P06LogP4 = N3.frac (58194070548791677423433722334846904724152333547322403369665691261918073983442401) (1994991142835411616943803735413908049197528249051309585223294668662376563866126010987075463388641) := rfl
  have hBridge3 : q11EdgeS002G022082P06LogY = N3.frac (-9345657093) (1090165970683) := rfl
  have hInt4 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9345657093 : Int) * (-9345657093 : Int) * (1188461843635207615486489 : Int) = (87341306499941210649 : Int) * 1090165970683 * 1090165970683 := rfl
  have hBridge8 : (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) = N3.frac (87341306499941210649) (1188461843635207615486489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P06LogY ^ 2) = (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) := pow_two q11EdgeS002G022082P06LogY
  have hBridge10 : (q11EdgeS002G022082P06LogY ^ 2) = N3.frac (87341306499941210649) (1188461843635207615486489) := hBridge9.trans hBridge8
  have hInt11 : (1994991142835411616943803735413908049197528249051309585223294668662376563866126010987075463388641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2370970851650083102693790411649321249897562799109923687139107043059613193581282181716125949306175086008572822809691571449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58194070548791677423433722334846904724152333547322403369665691261918073983442401 : Int) * (87341306499941210649 : Int) * (2370970851650083102693790411649321249897562799109923687139107043059613193581282181716125949306175086008572822809691571449 : Int) = (5082746152281215910849643348333834115360907062833826537312221331159695418601264136252249936499328249 : Int) * 1994991142835411616943803735413908049197528249051309585223294668662376563866126010987075463388641 * 1188461843635207615486489 := rfl
  have hBridge15 : (q11EdgeS002G022082P06LogP4 * (q11EdgeS002G022082P06LogY ^ 2)) = N3.frac (5082746152281215910849643348333834115360907062833826537312221331159695418601264136252249936499328249) (2370970851650083102693790411649321249897562799109923687139107043059613193581282181716125949306175086008572822809691571449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2370970851650083102693790411649321249897562799109923687139107043059613193581282181716125949306175086008572822809691571449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2370970851650083102693790411649321249897562799109923687139107043059613193581282181716125949306175086008572822809691571449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5082746152281215910849643348333834115360907062833826537312221331159695418601264136252249936499328249 : Int) * 2370970851650083102693790411649321249897562799109923687139107043059613193581282181716125949306175086008572822809691571449 = (5082746152281215910849643348333834115360907062833826537312221331159695418601264136252249936499328249 : Int) * 2370970851650083102693790411649321249897562799109923687139107043059613193581282181716125949306175086008572822809691571449 := rfl
  have hBridge19 : (q11EdgeS002G022082P06LogP4 * (q11EdgeS002G022082P06LogY ^ 2)) = q11EdgeS002G022082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P06LogY ^ 2) 4 q11EdgeS002G022082P06LogP4 q11EdgeS002G022082P06LogP5 q11EdgeS002G022082P06LogP4_exact hBridge19
theorem q11EdgeS002G022082P06LogP6_exact : (q11EdgeS002G022082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G022082P06LogP6 := by
  have hBridge1 : q11EdgeS002G022082P06LogP6 = N3.frac (443933689547790541714605015249621945398863328854000275306225092597681795226271577640848281372043520293960731780305323601) (2817808389557396096395239758146800963592354016527535170283452730484734277594942637773735674754602772597714748904055707013831086488585427037652561) := rfl
  have hBridge2 : q11EdgeS002G022082P06LogP5 = N3.frac (5082746152281215910849643348333834115360907062833826537312221331159695418601264136252249936499328249) (2370970851650083102693790411649321249897562799109923687139107043059613193581282181716125949306175086008572822809691571449) := rfl
  have hBridge3 : q11EdgeS002G022082P06LogY = N3.frac (-9345657093) (1090165970683) := rfl
  have hInt4 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9345657093 : Int) * (-9345657093 : Int) * (1188461843635207615486489 : Int) = (87341306499941210649 : Int) * 1090165970683 * 1090165970683 := rfl
  have hBridge8 : (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) = N3.frac (87341306499941210649) (1188461843635207615486489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P06LogY ^ 2) = (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) := pow_two q11EdgeS002G022082P06LogY
  have hBridge10 : (q11EdgeS002G022082P06LogY ^ 2) = N3.frac (87341306499941210649) (1188461843635207615486489) := hBridge9.trans hBridge8
  have hInt11 : (2370970851650083102693790411649321249897562799109923687139107043059613193581282181716125949306175086008572822809691571449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2817808389557396096395239758146800963592354016527535170283452730484734277594942637773735674754602772597714748904055707013831086488585427037652561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5082746152281215910849643348333834115360907062833826537312221331159695418601264136252249936499328249 : Int) * (87341306499941210649 : Int) * (2817808389557396096395239758146800963592354016527535170283452730484734277594942637773735674754602772597714748904055707013831086488585427037652561 : Int) = (443933689547790541714605015249621945398863328854000275306225092597681795226271577640848281372043520293960731780305323601 : Int) * 2370970851650083102693790411649321249897562799109923687139107043059613193581282181716125949306175086008572822809691571449 * 1188461843635207615486489 := rfl
  have hBridge15 : (q11EdgeS002G022082P06LogP5 * (q11EdgeS002G022082P06LogY ^ 2)) = N3.frac (443933689547790541714605015249621945398863328854000275306225092597681795226271577640848281372043520293960731780305323601) (2817808389557396096395239758146800963592354016527535170283452730484734277594942637773735674754602772597714748904055707013831086488585427037652561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2817808389557396096395239758146800963592354016527535170283452730484734277594942637773735674754602772597714748904055707013831086488585427037652561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2817808389557396096395239758146800963592354016527535170283452730484734277594942637773735674754602772597714748904055707013831086488585427037652561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (443933689547790541714605015249621945398863328854000275306225092597681795226271577640848281372043520293960731780305323601 : Int) * 2817808389557396096395239758146800963592354016527535170283452730484734277594942637773735674754602772597714748904055707013831086488585427037652561 = (443933689547790541714605015249621945398863328854000275306225092597681795226271577640848281372043520293960731780305323601 : Int) * 2817808389557396096395239758146800963592354016527535170283452730484734277594942637773735674754602772597714748904055707013831086488585427037652561 := rfl
  have hBridge19 : (q11EdgeS002G022082P06LogP5 * (q11EdgeS002G022082P06LogY ^ 2)) = q11EdgeS002G022082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P06LogY ^ 2) 5 q11EdgeS002G022082P06LogP5 q11EdgeS002G022082P06LogP6 q11EdgeS002G022082P06LogP5_exact hBridge19
def q11EdgeS002G022082P06LogPositive : QI := ⟨((743271373893 : Rat) / 1099511627776), ((743271373895 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G022082P06LogPositive_exact : logPos q11EdgeS002G022082P06LogArgument q11EdgeS002G022082P06LogK = q11EdgeS002G022082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G022082P06LogArgument q11EdgeS002G022082P06LogK q11EdgeS002G022082P06LogDown q11EdgeS002G022082P06LogUp q11EdgeS002G022082P06LogY q11EdgeS002G022082P06LogH0 q11EdgeS002G022082P06LogP6 q11EdgeS002G022082P06LogPositive
    q11EdgeS002G022082P06LogDown_exact q11EdgeS002G022082P06LogUp_exact q11EdgeS002G022082P06LogY_exact q11EdgeS002G022082P06LogH0_exact q11EdgeS002G022082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P06LogDown = N3.frac (540410156795) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G022082P06LogUp = N3.frac (1080820313591) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G022082P06LogY = N3.frac (-9345657093) (1090165970683) := rfl
  have hBridge7 : q11EdgeS002G022082P06LogH0 = N3.frac (912846140330072432179903845391433502351903093043101673998335643344173618078611221450686039397513586354445226360186794362028) (912823777885281994537109308484988681210561677657320619548556211577951079528793639960708490482877408113300536781731255007865) := rfl
  have hBridge8 : q11EdgeS002G022082P06LogP6 = N3.frac (443933689547790541714605015249621945398863328854000275306225092597681795226271577640848281372043520293960731780305323601) (2817808389557396096395239758146800963592354016527535170283452730484734277594942637773735674754602772597714748904055707013831086488585427037652561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (540410156795 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 540410156794 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G022082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1090165970683 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1090165970682 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-9345657093 : Int) * 1 < (0 : Int) * 1090165970683 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9345657092 rfl
  have hBridge16 : q11EdgeS002G022082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G022082P06LogY) = N3.frac (9345657093) (1090165970683) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-9345657093) (1090165970683))
  have hInt18 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (912823777885281994537109308484988681210561677657320619548556211577951079528793639960708490482877408113300536781731255007865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (995129419880831634593730072549412573786180014834933886651102727646066161734795048755762589507665717006727419323560998516888952524421795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-9345657093 : Int) * (912846140330072432179903845391433502351903093043101673998335643344173618078611221450686039397513586354445226360186794362028 : Int) * (995129419880831634593730072549412573786180014834933886651102727646066161734795048755762589507665717006727419323560998516888952524421795 : Int) = (-8531147006193414787005879824740425872692895323546902114322719175414194414019845993339997733811450294877289041813070287534419388064604 : Int) * 1090165970683 * 912823777885281994537109308484988681210561677657320619548556211577951079528793639960708490482877408113300536781731255007865 := rfl
  have hBridge22 : (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogH0) = N3.frac (-8531147006193414787005879824740425872692895323546902114322719175414194414019845993339997733811450294877289041813070287534419388064604) (995129419880831634593730072549412573786180014834933886651102727646066161734795048755762589507665717006727419323560998516888952524421795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (995129419880831634593730072549412573786180014834933886651102727646066161734795048755762589507665717006727419323560998516888952524421795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (995129419880831634593730072549412573786180014834933886651102727646066161734795048755762589507665717006727419323560998516888952524421795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8531147006193414787005879824740425872692895323546902114322719175414194414019845993339997733811450294877289041813070287534419388064604 : Int) * (995129419880831634593730072549412573786180014834933886651102727646066161734795048755762589507665717006727419323560998516888952524421795 : Int) = (-17062294012386829574011759649480851745385790647093804228645438350828388828039691986679995467622900589754578083626140575068838776129208 : Int) * 1 * 995129419880831634593730072549412573786180014834933886651102727646066161734795048755762589507665717006727419323560998516888952524421795 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogH0)) = N3.frac (-17062294012386829574011759649480851745385790647093804228645438350828388828039691986679995467622900589754578083626140575068838776129208) (995129419880831634593730072549412573786180014834933886651102727646066161734795048755762589507665717006727419323560998516888952524421795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2817808389557396096395239758146800963592354016527535170283452730484734277594942637773735674754602772597714748904055707013831086488585427037652561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3071878818200539716168631588160621429685858359144714203909481942181637128847613419400309013991917509411070812706535500272239017708429258066070577352265869163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9345657093 : Int) * (443933689547790541714605015249621945398863328854000275306225092597681795226271577640848281372043520293960731780305323601 : Int) * (3071878818200539716168631588160621429685858359144714203909481942181637128847613419400309013991917509411070812706535500272239017708429258066070577352265869163 : Int) = (4148852034543968638653410742461002499585345783441979234339575283690106664913378509523493947341498297339943558026080965217345951893 : Int) * 1090165970683 * 2817808389557396096395239758146800963592354016527535170283452730484734277594942637773735674754602772597714748904055707013831086488585427037652561 := rfl
  have hBridge32 : ((-q11EdgeS002G022082P06LogY) * q11EdgeS002G022082P06LogP6) = N3.frac (4148852034543968638653410742461002499585345783441979234339575283690106664913378509523493947341498297339943558026080965217345951893) (3071878818200539716168631588160621429685858359144714203909481942181637128847613419400309013991917509411070812706535500272239017708429258066070577352265869163) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1090165970683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-9345657093 : Int) * (-9345657093 : Int) * (1188461843635207615486489 : Int) = (87341306499941210649 : Int) * 1090165970683 * 1090165970683 := rfl
  have hBridge37 : (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) = N3.frac (87341306499941210649) (1188461843635207615486489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G022082P06LogY ^ 2) = (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogY) := pow_two q11EdgeS002G022082P06LogY
  have hBridge39 : (q11EdgeS002G022082P06LogY ^ 2) = N3.frac (87341306499941210649) (1188461843635207615486489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1188461843635207615486489 - (87341306499941210649 : Int) * 1) * (1188461843635207615486489 : Int) = (1188374502328707674275840 : Int) * 1 * 1188461843635207615486489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G022082P06LogY ^ 2)) = N3.frac (1188374502328707674275840) (1188461843635207615486489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3071878818200539716168631588160621429685858359144714203909481942181637128847613419400309013991917509411070812706535500272239017708429258066070577352265869163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1188461843635207615486489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3071653062606594468360166156522554760996345688362222701628013399569265708166422342350748733331303513694581255285714551210744748341107731435243779464133345280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1188374502328707674275840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4148852034543968638653410742461002499585345783441979234339575283690106664913378509523493947341498297339943558026080965217345951893 : Int) * 1188461843635207615486489 * (3071653062606594468360166156522554760996345688362222701628013399569265708166422342350748733331303513694581255285714551210744748341107731435243779464133345280 : Int) = (4148852034543968638653410742461002499585345783441979234339575283690106664913378509523493947341498297339943558026080965217345951893 : Int) * 3071878818200539716168631588160621429685858359144714203909481942181637128847613419400309013991917509411070812706535500272239017708429258066070577352265869163 * (1188374502328707674275840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G022082P06LogY) * q11EdgeS002G022082P06LogP6) / ((1 : Rat) - (q11EdgeS002G022082P06LogY ^ 2))) = N3.frac (4148852034543968638653410742461002499585345783441979234339575283690106664913378509523493947341498297339943558026080965217345951893) (3071653062606594468360166156522554760996345688362222701628013399569265708166422342350748733331303513694581255285714551210744748341107731435243779464133345280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3071653062606594468360166156522554760996345688362222701628013399569265708166422342350748733331303513694581255285714551210744748341107731435243779464133345280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1535826531303297234180083078261277380498172844181111350814006699784632854083211171175374366665651756847290627642857275605372374170553865717621889732066672640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4148852034543968638653410742461002499585345783441979234339575283690106664913378509523493947341498297339943558026080965217345951893 : Int) * (1535826531303297234180083078261277380498172844181111350814006699784632854083211171175374366665651756847290627642857275605372374170553865717621889732066672640 : Int) = (4148852034543968638653410742461002499585345783441979234339575283690106664913378509523493947341498297339943558026080965217345951893 : Int) * 1 * 3071653062606594468360166156522554760996345688362222701628013399569265708166422342350748733331303513694581255285714551210744748341107731435243779464133345280 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G022082P06LogY) * q11EdgeS002G022082P06LogP6) / ((1 : Rat) - (q11EdgeS002G022082P06LogY ^ 2)))) = N3.frac (4148852034543968638653410742461002499585345783441979234339575283690106664913378509523493947341498297339943558026080965217345951893) (1535826531303297234180083078261277380498172844181111350814006699784632854083211171175374366665651756847290627642857275605372374170553865717621889732066672640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G022082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G022082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G022082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G022082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1080820313591 : Int) * 549755813888 - (540410156795 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G022082P06LogUp - q11EdgeS002G022082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1080820313590 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (540410156795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1080820313590 : Int) = (1 : Int) * 1099511627776 * (540410156795 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G022082P06LogUp - q11EdgeS002G022082P06LogDown) / q11EdgeS002G022082P06LogDown) = N3.frac (1) (1080820313590) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (995129419880831634593730072549412573786180014834933886651102727646066161734795048755762589507665717006727419323560998516888952524421795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1535826531303297234180083078261277380498172844181111350814006699784632854083211171175374366665651756847290627642857275605372374170553865717621889732066672640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (118258642910353887031866397026118358298359309001945574012678515883416729764407260180503826233255185277241378328500010221613672811132647660256885509369133793280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17062294012386829574011759649480851745385790647093804228645438350828388828039691986679995467622900589754578083626140575068838776129208 : Int) * 1535826531303297234180083078261277380498172844181111350814006699784632854083211171175374366665651756847290627642857275605372374170553865717621889732066672640 - (4148852034543968638653410742461002499585345783441979234339575283690106664913378509523493947341498297339943558026080965217345951893 : Int) * 995129419880831634593730072549412573786180014834933886651102727646066161734795048755762589507665717006727419323560998516888952524421795) * (118258642910353887031866397026118358298359309001945574012678515883416729764407260180503826233255185277241378328500010221613672811132647660256885509369133793280 : Int) = (-2027639515555628740899736532809616778303783138772003066417831735535740228074879642190221459552524252554523127722022510443114282067271172494618639050605569233 : Int) * 995129419880831634593730072549412573786180014834933886651102727646066161734795048755762589507665717006727419323560998516888952524421795 * 1535826531303297234180083078261277380498172844181111350814006699784632854083211171175374366665651756847290627642857275605372374170553865717621889732066672640 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082P06LogY) * q11EdgeS002G022082P06LogP6) / ((1 : Rat) - (q11EdgeS002G022082P06LogY ^ 2))))) = N3.frac (-2027639515555628740899736532809616778303783138772003066417831735535740228074879642190221459552524252554523127722022510443114282067271172494618639050605569233) (118258642910353887031866397026118358298359309001945574012678515883416729764407260180503826233255185277241378328500010221613672811132647660256885509369133793280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G022082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (118258642910353887031866397026118358298359309001945574012678515883416729764407260180503826233255185277241378328500010221613672811132647660256885509369133793280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11278023043666256621538772299396358327709132099337155724780894840566323257866598146486647246671217467998636086320878050004355698693527952218712378441728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2027639515555628740899736532809616778303783138772003066417831735535740228074879642190221459552524252554523127722022510443114282067271172494618639050605569233 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 118258642910353887031866397026118358298359309001945574012678515883416729764407260180503826233255185277241378328500010221613672811132647660256885509369133793280) * (11278023043666256621538772299396358327709132099337155724780894840566323257866598146486647246671217467998636086320878050004355698693527952218712378441728000000000000000000000 : Int) = (7623959102115777325911488282168560318396414116908460517548398369900009215377255150846251820431877889049084928052469226931292969650376026383734724398084254157083342051261951 : Int) * 118258642910353887031866397026118358298359309001945574012678515883416729764407260180503826233255185277241378328500010221613672811132647660256885509369133793280 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082P06LogY) * q11EdgeS002G022082P06LogP6) / ((1 : Rat) - (q11EdgeS002G022082P06LogY ^ 2))))) + ((q11EdgeS002G022082P06LogK : Rat) * L2.lo)) = N3.frac (7623959102115777325911488282168560318396414116908460517548398369900009215377255150846251820431877889049084928052469226931292969650376026383734724398084254157083342051261951) (11278023043666256621538772299396358327709132099337155724780894840566323257866598146486647246671217467998636086320878050004355698693527952218712378441728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (995129419880831634593730072549412573786180014834933886651102727646066161734795048755762589507665717006727419323560998516888952524421795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1535826531303297234180083078261277380498172844181111350814006699784632854083211171175374366665651756847290627642857275605372374170553865717621889732066672640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (118258642910353887031866397026118358298359309001945574012678515883416729764407260180503826233255185277241378328500010221613672811132647660256885509369133793280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17062294012386829574011759649480851745385790647093804228645438350828388828039691986679995467622900589754578083626140575068838776129208 : Int) * 1535826531303297234180083078261277380498172844181111350814006699784632854083211171175374366665651756847290627642857275605372374170553865717621889732066672640 + (4148852034543968638653410742461002499585345783441979234339575283690106664913378509523493947341498297339943558026080965217345951893 : Int) * 995129419880831634593730072549412573786180014834933886651102727646066161734795048755762589507665717006727419323560998516888952524421795) * (118258642910353887031866397026118358298359309001945574012678515883416729764407260180503826233255185277241378328500010221613672811132647660256885509369133793280 : Int) = (-2027639515555628740899735893886403458532612786146748727423446799392489578010077553895627771276097855894232661103954619852376491715963236478149995579328977711 : Int) * 995129419880831634593730072549412573786180014834933886651102727646066161734795048755762589507665717006727419323560998516888952524421795 * 1535826531303297234180083078261277380498172844181111350814006699784632854083211171175374366665651756847290627642857275605372374170553865717621889732066672640 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P06LogY) * q11EdgeS002G022082P06LogP6) / ((1 : Rat) - (q11EdgeS002G022082P06LogY ^ 2))))) = N3.frac (-2027639515555628740899735893886403458532612786146748727423446799392489578010077553895627771276097855894232661103954619852376491715963236478149995579328977711) (118258642910353887031866397026118358298359309001945574012678515883416729764407260180503826233255185277241378328500010221613672811132647660256885509369133793280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (118258642910353887031866397026118358298359309001945574012678515883416729764407260180503826233255185277241378328500010221613672811132647660256885509369133793280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1080820313590 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (118258642910353887031866397026118358298359309001945574012678515883416729764407260180503826233255185277241378328500010221613672811132647660256885509369133793280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2027639515555628740899735893886403458532612786146748727423446799392489578010077553895627771276097855894232661103954619852376491715963236478149995579328977711 : Int) * 1080820313590 + (1 : Int) * 118258642910353887031866397026118358298359309001945574012678515883416729764407260180503826233255185277241378328500010221613672811132647660256885509369133793280) * (118258642910353887031866397026118358298359309001945574012678515883416729764407260180503826233255185277241378328500010221613672811132647660256885509369133793280 : Int) = (-2027639515446213104069639917237128760081376066827124277875035000826379954264125573666426072468578475069254818010340916736058464685149987076394136357962799919 : Int) * 118258642910353887031866397026118358298359309001945574012678515883416729764407260180503826233255185277241378328500010221613672811132647660256885509369133793280 * 1080820313590 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P06LogY) * q11EdgeS002G022082P06LogP6) / ((1 : Rat) - (q11EdgeS002G022082P06LogY ^ 2))))) + ((q11EdgeS002G022082P06LogUp - q11EdgeS002G022082P06LogDown) / q11EdgeS002G022082P06LogDown)) = N3.frac (-2027639515446213104069639917237128760081376066827124277875035000826379954264125573666426072468578475069254818010340916736058464685149987076394136357962799919) (118258642910353887031866397026118358298359309001945574012678515883416729764407260180503826233255185277241378328500010221613672811132647660256885509369133793280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G022082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (118258642910353887031866397026118358298359309001945574012678515883416729764407260180503826233255185277241378328500010221613672811132647660256885509369133793280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11278023043666256621538772299396358327709132099337155724780894840566323257866598146486647246671217467998636086320878050004355698693527952218712378441728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2027639515446213104069639917237128760081376066827124277875035000826379954264125573666426072468578475069254818010340916736058464685149987076394136357962799919 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 118258642910353887031866397026118358298359309001945574012678515883416729764407260180503826233255185277241378328500010221613672811132647660256885509369133793280) * (11278023043666256621538772299396358327709132099337155724780894840566323257866598146486647246671217467998636086320878050004355698693527952218712378441728000000000000000000000 : Int) = (7623959102126212014188575995265449995945230174969201670010514234053995750242008166784744797273647397188292018043555879590165306582617580228171195908377777656978140855484929 : Int) * 118258642910353887031866397026118358298359309001945574012678515883416729764407260180503826233255185277241378328500010221613672811132647660256885509369133793280 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P06LogY) * q11EdgeS002G022082P06LogP6) / ((1 : Rat) - (q11EdgeS002G022082P06LogY ^ 2))))) + ((q11EdgeS002G022082P06LogUp - q11EdgeS002G022082P06LogDown) / q11EdgeS002G022082P06LogDown)) + ((q11EdgeS002G022082P06LogK : Rat) * L2.hi)) = N3.frac (7623959102126212014188575995265449995945230174969201670010514234053995750242008166784744797273647397188292018043555879590165306582617580228171195908377777656978140855484929) (11278023043666256621538772299396358327709132099337155724780894840566323257866598146486647246671217467998636086320878050004355698693527952218712378441728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11278023043666256621538772299396358327709132099337155724780894840566323257866598146486647246671217467998636086320878050004355698693527952218712378441728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (743271373893 : Int) * 11278023043666256621538772299396358327709132099337155724780894840566323257866598146486647246671217467998636086320878050004355698693527952218712378441728000000000000000000000 ≤ (7623959102115777325911488282168560318396414116908460517548398369900009215377255150846251820431877889049084928052469226931292969650376026383734724398084254157083342051261951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2237642369061121285081762093183576966451898255081010004777816694780256380585192978895834810495089076390713362530055570427444186865682485323435103242496219277218578983550976 rfl
  have hInt115 : (7623959102115777325911488282168560318396414116908460517548398369900009215377255150846251820431877889049084928052469226931292969650376026383734724398084254157083342051261951 : Int) * 1099511627776 < ((743271373893 : Int)+1) * 11278023043666256621538772299396358327709132099337155724780894840566323257866598146486647246671217467998636086320878050004355698693527952218712378441728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9040380674605135336457010206212781361257233844256145720003078145786066877281405167590812436176128391607922723790822479576911511827845466895277275199231780722781421016449023 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082P06LogY) * q11EdgeS002G022082P06LogP6) / ((1 : Rat) - (q11EdgeS002G022082P06LogY ^ 2))))) + ((q11EdgeS002G022082P06LogK : Rat) * L2.lo))) = N3.frac (743271373893) 1099511627776 := root129_rdn_cert (743271373893 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11278023043666256621538772299396358327709132099337155724780894840566323257866598146486647246671217467998636086320878050004355698693527952218712378441728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((743271373895 : Int)-1) * 11278023043666256621538772299396358327709132099337155724780894840566323257866598146486647246671217467998636086320878050004355698693527952218712378441728000000000000000000000 < (7623959102126212014188575995265449995945230174969201670010514234053995750242008166784744797273647397188292018043555879590165306582617580228171195908377777656978140855484929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2432680418270721015433433158177724338715996580355058249059545922944297685456280096047051046166339930451880072233019149369121572096050004809403887720607017264443462625787903 rfl
  have hInt119 : (7623959102126212014188575995265449995945230174969201670010514234053995750242008166784744797273647397188292018043555879590165306582617580228171195908377777656978140855484929 : Int) * 1099511627776 ≤ (743271373895 : Int) * 11278023043666256621538772299396358327709132099337155724780894840566323257866598146486647246671217467998636086320878050004355698693527952218712378441728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8845342625395535606105339141218633988993135518982097475721348917622025572410318050439596200504877537546756014087858900635234126597477947409308490721120982735556537374212096 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P06LogY) * q11EdgeS002G022082P06LogP6) / ((1 : Rat) - (q11EdgeS002G022082P06LogY ^ 2))))) + ((q11EdgeS002G022082P06LogUp - q11EdgeS002G022082P06LogDown) / q11EdgeS002G022082P06LogDown)) + ((q11EdgeS002G022082P06LogK : Rat) * L2.hi))) = N3.frac (743271373895) 1099511627776 := root129_rup_cert (743271373895 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G022082P06LogPositive.lo = N3.frac (743271373893) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G022082P06LogPositive.hi = N3.frac (743271373895) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (743271373893 : Int) * 1099511627776 = (743271373893 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082P06LogY) * q11EdgeS002G022082P06LogP6) / ((1 : Rat) - (q11EdgeS002G022082P06LogY ^ 2))))) + ((q11EdgeS002G022082P06LogK : Rat) * L2.lo))) = q11EdgeS002G022082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (743271373895 : Int) * 1099511627776 = (743271373895 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G022082P06LogY * q11EdgeS002G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P06LogY) * q11EdgeS002G022082P06LogP6) / ((1 : Rat) - (q11EdgeS002G022082P06LogY ^ 2))))) + ((q11EdgeS002G022082P06LogUp - q11EdgeS002G022082P06LogDown) / q11EdgeS002G022082P06LogDown)) + ((q11EdgeS002G022082P06LogK : Rat) * L2.hi))) = q11EdgeS002G022082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G022082P06LogValue : QI := ⟨((743271373893 : Rat) / 1099511627776), ((743271373895 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G022082P06LogValue_exact : logI q11EdgeS002G022082P06LogArgument = q11EdgeS002G022082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G022082P06LogArgument q11EdgeS002G022082P06LogK q11EdgeS002G022082P06LogPositive q11EdgeS002G022082P06LogValue q11EdgeS002G022082P06LogK_exact q11EdgeS002G022082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P06LogArgument = N3.frac (49761971527616060830232579604322008090243921) (25311268500262949416796221301077248025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25311268500262949416796221301077248025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25311268500262949416796221301077248024999999 rfl
  have hInt7 : (0 : Int) * 25311268500262949416796221301077248025000000 < (49761971527616060830232579604322008090243921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49761971527616060830232579604322008090243920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G022082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082P06LogPositive.lo = N3.frac (743271373893) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G022082P06LogPositive.hi = N3.frac (743271373895) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G022082P06LogValue.lo = N3.frac (743271373893) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G022082P06LogValue.hi = N3.frac (743271373895) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (743271373893 : Int) * 1099511627776 = (743271373893 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G022082P06LogPositive.lo = q11EdgeS002G022082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (743271373895 : Int) * 1099511627776 = (743271373895 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G022082P06LogPositive.hi = q11EdgeS002G022082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G022082P06AtanMagnitude : Rat := ((2332102883120379487363 : Rat) / 300672729150000000000)
def q11EdgeS002G022082P06AtanReduced : Rat := ((300672729150000000000 : Rat) / 2332102883120379487363)
def q11EdgeS002G022082P06AtanRatio : Rat := ((-1129411966520379487363 : Rat) / 9629084261631517949452)
def q11EdgeS002G022082P06AtanDown : Rat := ((-32240905677 : Rat) / 274877906944)
def q11EdgeS002G022082P06AtanUp : Rat := ((-128963622707 : Rat) / 1099511627776)
def q11EdgeS002G022082P06AtanIndex : Nat := 1
theorem q11EdgeS002G022082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G022082P06AtanArgument = q11EdgeS002G022082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G022082P06AtanArgument = N3.frac (2332102883120379487363) (300672729150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (300672729150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300672729149999999999 rfl
  have hInt5 : (0 : Int) * 300672729150000000000 ≤ (2332102883120379487363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2332102883120379487363 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G022082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G022082P06AtanMagnitude = N3.frac (2332102883120379487363) (300672729150000000000) := rfl
  have hInt8 : (300672729150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (300672729150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2332102883120379487363 : Int) * 300672729150000000000 = (2332102883120379487363 : Int) * 300672729150000000000 := rfl
  have hBridge11 : q11EdgeS002G022082P06AtanArgument = q11EdgeS002G022082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G022082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G022082P06AtanMagnitude = q11EdgeS002G022082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G022082P06AtanMagnitude = N3.frac (2332102883120379487363) (300672729150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (300672729150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300672729149999999999 rfl
  have hInt5 : (1 : Int) * 300672729150000000000 < (2332102883120379487363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2031430153970379487362 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G022082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (300672729150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2332102883120379487363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2332102883120379487363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 300672729150000000000 * (2332102883120379487363 : Int) = (300672729150000000000 : Int) * 1 * (2332102883120379487363 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G022082P06AtanMagnitude) = N3.frac (300672729150000000000) (2332102883120379487363) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G022082P06AtanReduced = N3.frac (300672729150000000000) (2332102883120379487363) := rfl
  have hInt14 : (2332102883120379487363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2332102883120379487363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (300672729150000000000 : Int) * 2332102883120379487363 = (300672729150000000000 : Int) * 2332102883120379487363 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G022082P06AtanMagnitude) = q11EdgeS002G022082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G022082P06AtanIndex_exact : atIdx q11EdgeS002G022082P06AtanReduced = q11EdgeS002G022082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G022082P06AtanReduced = N3.frac (300672729150000000000) (2332102883120379487363) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2332102883120379487363 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2332102883120379487362 rfl
  have hInt12 : (1 : Int) * 2332102883120379487363 ≤ (300672729150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73278950079620512637 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G022082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2332102883120379487363 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2332102883120379487362 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (300672729150000000000 : Int) * 8 < (3 : Int) * 2332102883120379487363 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4590926816161138462088 rfl
  have hBridge25 : q11EdgeS002G022082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G022082P06AtanIndex]
theorem q11EdgeS002G022082P06AtanRatio_exact : (q11EdgeS002G022082P06AtanReduced - (q11EdgeS002G022082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G022082P06AtanReduced * ((q11EdgeS002G022082P06AtanIndex : Rat) / 4)) = q11EdgeS002G022082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G022082P06AtanReduced = N3.frac (300672729150000000000) (2332102883120379487363) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G022082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G022082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G022082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G022082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2332102883120379487363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9328411532481517949452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((300672729150000000000 : Int) * 4 - (1 : Int) * 2332102883120379487363) * (9328411532481517949452 : Int) = (-1129411966520379487363 : Int) * 2332102883120379487363 * 4 := rfl
  have hBridge16 : (q11EdgeS002G022082P06AtanReduced - ((q11EdgeS002G022082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1129411966520379487363) (9328411532481517949452) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2332102883120379487363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2332102883120379487363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (300672729150000000000 : Int) * (1 : Int) * (2332102883120379487363 : Int) = (75168182287500000000 : Int) * 2332102883120379487363 * 4 := rfl
  have hBridge22 : (q11EdgeS002G022082P06AtanReduced * ((q11EdgeS002G022082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (75168182287500000000) (2332102883120379487363) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2332102883120379487363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2332102883120379487363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2332102883120379487363 + (75168182287500000000 : Int) * 1) * (2332102883120379487363 : Int) = (2407271065407879487363 : Int) * 1 * 2332102883120379487363 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G022082P06AtanReduced * ((q11EdgeS002G022082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2407271065407879487363) (2332102883120379487363) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9328411532481517949452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2332102883120379487363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9629084261631517949452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2407271065407879487363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1129411966520379487363 : Int) * 2332102883120379487363 * (9629084261631517949452 : Int) = (-1129411966520379487363 : Int) * 9328411532481517949452 * (2407271065407879487363 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082P06AtanReduced - ((q11EdgeS002G022082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082P06AtanReduced * ((q11EdgeS002G022082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1129411966520379487363) (9629084261631517949452) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G022082P06AtanRatio = N3.frac (-1129411966520379487363) (9629084261631517949452) := rfl
  have hInt35 : (9629084261631517949452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9629084261631517949452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1129411966520379487363 : Int) * 9629084261631517949452 = (-1129411966520379487363 : Int) * 9629084261631517949452 := rfl
  have hBridge38 : ((q11EdgeS002G022082P06AtanReduced - ((q11EdgeS002G022082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082P06AtanReduced * ((q11EdgeS002G022082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G022082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G022082P06AtanDown_exact : rdn q11EdgeS002G022082P06AtanRatio = q11EdgeS002G022082P06AtanDown := by
  have hBridge1 : q11EdgeS002G022082P06AtanRatio = N3.frac (-1129411966520379487363) (9629084261631517949452) := rfl
  have hInt2 : 0 < (9629084261631517949452 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-128963622708 : Int) * 9629084261631517949452 ≤ (-1129411966520379487363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2072176526724991561328 rfl
  have hInt4 : (-1129411966520379487363 : Int) * 1099511627776 < ((-128963622708 : Int)+1) * 9629084261631517949452 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7556907734906526388123 rfl
  have hBridge5 : (rdn q11EdgeS002G022082P06AtanRatio) = N3.frac (-128963622708) 1099511627776 := root129_rdn_cert (-128963622708 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082P06AtanDown = N3.frac (-32240905677) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-128963622708 : Int) * 274877906944 = (-32240905677 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G022082P06AtanRatio) = q11EdgeS002G022082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G022082P06AtanUp_exact : rup q11EdgeS002G022082P06AtanRatio = q11EdgeS002G022082P06AtanUp := by
  have hBridge1 : q11EdgeS002G022082P06AtanRatio = N3.frac (-1129411966520379487363) (9629084261631517949452) := rfl
  have hInt2 : 0 < (9629084261631517949452 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-128963622707 : Int)-1) * 9629084261631517949452 < (-1129411966520379487363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2072176526724991561327 rfl
  have hInt4 : (-1129411966520379487363 : Int) * 1099511627776 ≤ (-128963622707 : Int) * 9629084261631517949452 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7556907734906526388124 rfl
  have hBridge5 : (rup q11EdgeS002G022082P06AtanRatio) = N3.frac (-128963622707) 1099511627776 := root129_rup_cert (-128963622707 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082P06AtanUp = N3.frac (-128963622707) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-128963622707 : Int) * 1099511627776 = (-128963622707 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G022082P06AtanRatio) = q11EdgeS002G022082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G022082P06AtanH0 : Rat := ((943798483262703102076169216438517939590683365684716195110882975660135976209705317559728784344220738358642337774793477 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G022082P06AtanH1 : Rat := ((12445571160989476166211990995114373812686601526999022445535803984326850291985203544200562815881 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G022082P06AtanH2 : Rat := ((32891717667409418821766739975141912705551763525607980950953636272286517 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G022082P06AtanH3 : Rat := ((62134503705757869364376004782822809356699845111 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G022082P06AtanH4 : Rat := ((821781216995198660155535 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G022082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082P06AtanP1 : Rat := ((1039475998873210828329 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G022082P06AtanP2 : Rat := ((1080510352233459399245885045395018308932241 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G022082P06AtanP3 : Rat := ((1123164577680720077715435442159951959339711232404360983144255289 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G022082P06AtanP4 : Rat := ((1167502621283674499368262860998863974964117773661208845657613424863377389805529282081 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G022082P06AtanP5 : Rat := ((1213590953445939522345371601841304607308698736872437977917791196240203759368957950617987136468214706872649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G022082P06AtanP6 : Rat := ((1261498668556710285748708173733689285567366891345849757220695547174671911628371531108974461820162502586800805946787762404473521 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G022082P06AtanH6_exact : hsum (-q11EdgeS002G022082P06AtanDown ^ 2) 6 0 = q11EdgeS002G022082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G022082P06AtanDown = N3.frac (-32240905677) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32240905677 : Int) * (-32240905677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1039475998873210828329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P06AtanDown ^ 2) = (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) := pow_two q11EdgeS002G022082P06AtanDown
  have hBridge8 : (q11EdgeS002G022082P06AtanDown ^ 2) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P06AtanDown ^ 2)) = N3.frac (-1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G022082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G022082P06AtanH5_exact : hsum (-q11EdgeS002G022082P06AtanDown ^ 2) 5 1 = q11EdgeS002G022082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G022082P06AtanDown = N3.frac (-32240905677) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32240905677 : Int) * (-32240905677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1039475998873210828329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P06AtanDown ^ 2) = (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) := pow_two q11EdgeS002G022082P06AtanDown
  have hBridge8 : (q11EdgeS002G022082P06AtanDown ^ 2) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P06AtanDown ^ 2)) = N3.frac (-1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1039475998873210828329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P06AtanDown ^ 2)) * q11EdgeS002G022082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082P06AtanDown ^ 2)) * q11EdgeS002G022082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082P06AtanDown ^ 2)) * q11EdgeS002G022082P06AtanH6)) = q11EdgeS002G022082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P06AtanDown ^ 2) 5 0 q11EdgeS002G022082P06AtanH6 q11EdgeS002G022082P06AtanH5 q11EdgeS002G022082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d3907d2f25fe8502 : q11EdgeS002G022082P06AtanH4 = N3.frac (821781216995198660155535) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G022082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P06AtanH4_exact : hsum (-q11EdgeS002G022082P06AtanDown ^ 2) 4 2 = q11EdgeS002G022082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G022082P06AtanDown = N3.frac (-32240905677) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32240905677 : Int) * (-32240905677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1039475998873210828329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P06AtanDown ^ 2) = (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) := pow_two q11EdgeS002G022082P06AtanDown
  have hBridge8 : (q11EdgeS002G022082P06AtanDown ^ 2) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P06AtanDown ^ 2)) = N3.frac (-1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P06AtanH4 = N3.frac (821781216995198660155535) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d3907d2f25fe8502
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1039475998873210828329 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1039475998873210828329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P06AtanDown ^ 2)) * q11EdgeS002G022082P06AtanH5) = N3.frac (-1039475998873210828329) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1039475998873210828329 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (821781216995198660155535 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082P06AtanDown ^ 2)) * q11EdgeS002G022082P06AtanH5)) = N3.frac (821781216995198660155535) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (821781216995198660155535 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (821781216995198660155535 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082P06AtanDown ^ 2)) * q11EdgeS002G022082P06AtanH5)) = q11EdgeS002G022082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P06AtanDown ^ 2) 4 1 q11EdgeS002G022082P06AtanH5 q11EdgeS002G022082P06AtanH4 q11EdgeS002G022082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1dda9a98b1ec5e0c : q11EdgeS002G022082P06AtanH3 = N3.frac (62134503705757869364376004782822809356699845111) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G022082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P06AtanH3_exact : hsum (-q11EdgeS002G022082P06AtanDown ^ 2) 3 3 = q11EdgeS002G022082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G022082P06AtanDown = N3.frac (-32240905677) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32240905677 : Int) * (-32240905677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1039475998873210828329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P06AtanDown ^ 2) = (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) := pow_two q11EdgeS002G022082P06AtanDown
  have hBridge8 : (q11EdgeS002G022082P06AtanDown ^ 2) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P06AtanDown ^ 2)) = N3.frac (-1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P06AtanH3 = N3.frac (62134503705757869364376004782822809356699845111) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1dda9a98b1ec5e0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P06AtanH4 = N3.frac (821781216995198660155535) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d3907d2f25fe8502
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1039475998873210828329 : Int) * (821781216995198660155535 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-94913539043480771741225410422139520591572335 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P06AtanDown ^ 2)) * q11EdgeS002G022082P06AtanH4) = N3.frac (-94913539043480771741225410422139520591572335) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-94913539043480771741225410422139520591572335 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62134503705757869364376004782822809356699845111 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082P06AtanDown ^ 2)) * q11EdgeS002G022082P06AtanH4)) = N3.frac (62134503705757869364376004782822809356699845111) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62134503705757869364376004782822809356699845111 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62134503705757869364376004782822809356699845111 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082P06AtanDown ^ 2)) * q11EdgeS002G022082P06AtanH4)) = q11EdgeS002G022082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P06AtanDown ^ 2) 3 2 q11EdgeS002G022082P06AtanH4 q11EdgeS002G022082P06AtanH3 q11EdgeS002G022082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_21fcc2c04fbeff92 : q11EdgeS002G022082P06AtanH2 = N3.frac (32891717667409418821766739975141912705551763525607980950953636272286517) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G022082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P06AtanH2_exact : hsum (-q11EdgeS002G022082P06AtanDown ^ 2) 2 4 = q11EdgeS002G022082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G022082P06AtanDown = N3.frac (-32240905677) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32240905677 : Int) * (-32240905677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1039475998873210828329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P06AtanDown ^ 2) = (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) := pow_two q11EdgeS002G022082P06AtanDown
  have hBridge8 : (q11EdgeS002G022082P06AtanDown ^ 2) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P06AtanDown ^ 2)) = N3.frac (-1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P06AtanH2 = N3.frac (32891717667409418821766739975141912705551763525607980950953636272286517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_21fcc2c04fbeff92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P06AtanH3 = N3.frac (62134503705757869364376004782822809356699845111) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1dda9a98b1ec5e0c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1039475998873210828329 : Int) * (62134503705757869364376004782822809356699845111 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-64587325304033881052604522413254456873839680592400869153202310949519 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P06AtanDown ^ 2)) * q11EdgeS002G022082P06AtanH3) = N3.frac (-64587325304033881052604522413254456873839680592400869153202310949519) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-64587325304033881052604522413254456873839680592400869153202310949519 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32891717667409418821766739975141912705551763525607980950953636272286517 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082P06AtanDown ^ 2)) * q11EdgeS002G022082P06AtanH3)) = N3.frac (32891717667409418821766739975141912705551763525607980950953636272286517) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32891717667409418821766739975141912705551763525607980950953636272286517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32891717667409418821766739975141912705551763525607980950953636272286517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082P06AtanDown ^ 2)) * q11EdgeS002G022082P06AtanH3)) = q11EdgeS002G022082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P06AtanDown ^ 2) 2 3 q11EdgeS002G022082P06AtanH3 q11EdgeS002G022082P06AtanH2 q11EdgeS002G022082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d5dc550334e732ba : q11EdgeS002G022082P06AtanH1 = N3.frac (12445571160989476166211990995114373812686601526999022445535803984326850291985203544200562815881) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G022082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P06AtanH1_exact : hsum (-q11EdgeS002G022082P06AtanDown ^ 2) 1 5 = q11EdgeS002G022082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G022082P06AtanDown = N3.frac (-32240905677) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32240905677 : Int) * (-32240905677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1039475998873210828329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P06AtanDown ^ 2) = (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) := pow_two q11EdgeS002G022082P06AtanDown
  have hBridge8 : (q11EdgeS002G022082P06AtanDown ^ 2) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P06AtanDown ^ 2)) = N3.frac (-1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P06AtanH1 = N3.frac (12445571160989476166211990995114373812686601526999022445535803984326850291985203544200562815881) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d5dc550334e732ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P06AtanH2 = N3.frac (32891717667409418821766739975141912705551763525607980950953636272286517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_21fcc2c04fbeff92
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1039475998873210828329 : Int) * (32891717667409418821766739975141912705551763525607980950953636272286517 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-34190151076986041733878148495798553130147925994381619460940394565379504852316855296388340093 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P06AtanDown ^ 2)) * q11EdgeS002G022082P06AtanH2) = N3.frac (-34190151076986041733878148495798553130147925994381619460940394565379504852316855296388340093) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-34190151076986041733878148495798553130147925994381619460940394565379504852316855296388340093 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12445571160989476166211990995114373812686601526999022445535803984326850291985203544200562815881 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082P06AtanDown ^ 2)) * q11EdgeS002G022082P06AtanH2)) = N3.frac (12445571160989476166211990995114373812686601526999022445535803984326850291985203544200562815881) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12445571160989476166211990995114373812686601526999022445535803984326850291985203544200562815881 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12445571160989476166211990995114373812686601526999022445535803984326850291985203544200562815881 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082P06AtanDown ^ 2)) * q11EdgeS002G022082P06AtanH2)) = q11EdgeS002G022082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P06AtanDown ^ 2) 1 4 q11EdgeS002G022082P06AtanH2 q11EdgeS002G022082P06AtanH1 q11EdgeS002G022082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d139bb2a51c1fe53 : q11EdgeS002G022082P06AtanH0 = N3.frac (943798483262703102076169216438517939590683365684716195110882975660135976209705317559728784344220738358642337774793477) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G022082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P06AtanH0_exact : hsum (-q11EdgeS002G022082P06AtanDown ^ 2) 0 6 = q11EdgeS002G022082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G022082P06AtanDown = N3.frac (-32240905677) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32240905677 : Int) * (-32240905677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1039475998873210828329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P06AtanDown ^ 2) = (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) := pow_two q11EdgeS002G022082P06AtanDown
  have hBridge8 : (q11EdgeS002G022082P06AtanDown ^ 2) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P06AtanDown ^ 2)) = N3.frac (-1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P06AtanH0 = N3.frac (943798483262703102076169216438517939590683365684716195110882975660135976209705317559728784344220738358642337774793477) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d139bb2a51c1fe53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P06AtanH1 = N3.frac (12445571160989476166211990995114373812686601526999022445535803984326850291985203544200562815881) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d5dc550334e732ba
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1039475998873210828329 : Int) * (12445571160989476166211990995114373812686601526999022445535803984326850291985203544200562815881 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-4312290838039053969295185971187767594047860510858615336622834379526703916946312777426997413947544248267148241964283 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P06AtanDown ^ 2)) * q11EdgeS002G022082P06AtanH1) = N3.frac (-4312290838039053969295185971187767594047860510858615336622834379526703916946312777426997413947544248267148241964283) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-4312290838039053969295185971187767594047860510858615336622834379526703916946312777426997413947544248267148241964283 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (943798483262703102076169216438517939590683365684716195110882975660135976209705317559728784344220738358642337774793477 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082P06AtanDown ^ 2)) * q11EdgeS002G022082P06AtanH1)) = N3.frac (943798483262703102076169216438517939590683365684716195110882975660135976209705317559728784344220738358642337774793477) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (943798483262703102076169216438517939590683365684716195110882975660135976209705317559728784344220738358642337774793477 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (943798483262703102076169216438517939590683365684716195110882975660135976209705317559728784344220738358642337774793477 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082P06AtanDown ^ 2)) * q11EdgeS002G022082P06AtanH1)) = q11EdgeS002G022082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P06AtanDown ^ 2) 0 5 q11EdgeS002G022082P06AtanH1 q11EdgeS002G022082P06AtanH0 q11EdgeS002G022082P06AtanH1_exact hBridge33
theorem q11EdgeS002G022082P06AtanP0_exact : (q11EdgeS002G022082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G022082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G022082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_460363750a483564 : q11EdgeS002G022082P06AtanP1 = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G022082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P06AtanP1_exact : (q11EdgeS002G022082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G022082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G022082P06AtanP1 = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_460363750a483564
  have hBridge2 : q11EdgeS002G022082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082P06AtanDown = N3.frac (-32240905677) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32240905677 : Int) * (-32240905677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1039475998873210828329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P06AtanDown ^ 2) = (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) := pow_two q11EdgeS002G022082P06AtanDown
  have hBridge10 : (q11EdgeS002G022082P06AtanDown ^ 2) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1039475998873210828329 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1039475998873210828329 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P06AtanP0 * (q11EdgeS002G022082P06AtanDown ^ 2)) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1039475998873210828329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1039475998873210828329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P06AtanP0 * (q11EdgeS002G022082P06AtanDown ^ 2)) = q11EdgeS002G022082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P06AtanDown ^ 2) 0 q11EdgeS002G022082P06AtanP0 q11EdgeS002G022082P06AtanP1 q11EdgeS002G022082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_89efea6e3f90f558 : q11EdgeS002G022082P06AtanP2 = N3.frac (1080510352233459399245885045395018308932241) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G022082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P06AtanP2_exact : (q11EdgeS002G022082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G022082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G022082P06AtanP2 = N3.frac (1080510352233459399245885045395018308932241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_89efea6e3f90f558
  have hBridge2 : q11EdgeS002G022082P06AtanP1 = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_460363750a483564
  have hBridge3 : q11EdgeS002G022082P06AtanDown = N3.frac (-32240905677) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32240905677 : Int) * (-32240905677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1039475998873210828329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P06AtanDown ^ 2) = (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) := pow_two q11EdgeS002G022082P06AtanDown
  have hBridge10 : (q11EdgeS002G022082P06AtanDown ^ 2) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1039475998873210828329 : Int) * (1039475998873210828329 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1080510352233459399245885045395018308932241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P06AtanP1 * (q11EdgeS002G022082P06AtanDown ^ 2)) = N3.frac (1080510352233459399245885045395018308932241) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1080510352233459399245885045395018308932241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1080510352233459399245885045395018308932241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P06AtanP1 * (q11EdgeS002G022082P06AtanDown ^ 2)) = q11EdgeS002G022082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P06AtanDown ^ 2) 1 q11EdgeS002G022082P06AtanP1 q11EdgeS002G022082P06AtanP2 q11EdgeS002G022082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_247ffa8c7cfb731b : q11EdgeS002G022082P06AtanP3 = N3.frac (1123164577680720077715435442159951959339711232404360983144255289) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G022082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P06AtanP3_exact : (q11EdgeS002G022082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G022082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G022082P06AtanP3 = N3.frac (1123164577680720077715435442159951959339711232404360983144255289) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_247ffa8c7cfb731b
  have hBridge2 : q11EdgeS002G022082P06AtanP2 = N3.frac (1080510352233459399245885045395018308932241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_89efea6e3f90f558
  have hBridge3 : q11EdgeS002G022082P06AtanDown = N3.frac (-32240905677) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32240905677 : Int) * (-32240905677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1039475998873210828329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P06AtanDown ^ 2) = (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) := pow_two q11EdgeS002G022082P06AtanDown
  have hBridge10 : (q11EdgeS002G022082P06AtanDown ^ 2) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1080510352233459399245885045395018308932241 : Int) * (1039475998873210828329 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1123164577680720077715435442159951959339711232404360983144255289 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P06AtanP2 * (q11EdgeS002G022082P06AtanDown ^ 2)) = N3.frac (1123164577680720077715435442159951959339711232404360983144255289) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1123164577680720077715435442159951959339711232404360983144255289 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1123164577680720077715435442159951959339711232404360983144255289 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P06AtanP2 * (q11EdgeS002G022082P06AtanDown ^ 2)) = q11EdgeS002G022082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P06AtanDown ^ 2) 2 q11EdgeS002G022082P06AtanP2 q11EdgeS002G022082P06AtanP3 q11EdgeS002G022082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_18c26313c4002b75 : q11EdgeS002G022082P06AtanP4 = N3.frac (1167502621283674499368262860998863974964117773661208845657613424863377389805529282081) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G022082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P06AtanP4_exact : (q11EdgeS002G022082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G022082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G022082P06AtanP4 = N3.frac (1167502621283674499368262860998863974964117773661208845657613424863377389805529282081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_18c26313c4002b75
  have hBridge2 : q11EdgeS002G022082P06AtanP3 = N3.frac (1123164577680720077715435442159951959339711232404360983144255289) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_247ffa8c7cfb731b
  have hBridge3 : q11EdgeS002G022082P06AtanDown = N3.frac (-32240905677) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32240905677 : Int) * (-32240905677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1039475998873210828329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P06AtanDown ^ 2) = (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) := pow_two q11EdgeS002G022082P06AtanDown
  have hBridge10 : (q11EdgeS002G022082P06AtanDown ^ 2) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1123164577680720077715435442159951959339711232404360983144255289 : Int) * (1039475998873210828329 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1167502621283674499368262860998863974964117773661208845657613424863377389805529282081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P06AtanP3 * (q11EdgeS002G022082P06AtanDown ^ 2)) = N3.frac (1167502621283674499368262860998863974964117773661208845657613424863377389805529282081) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1167502621283674499368262860998863974964117773661208845657613424863377389805529282081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1167502621283674499368262860998863974964117773661208845657613424863377389805529282081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P06AtanP3 * (q11EdgeS002G022082P06AtanDown ^ 2)) = q11EdgeS002G022082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P06AtanDown ^ 2) 3 q11EdgeS002G022082P06AtanP3 q11EdgeS002G022082P06AtanP4 q11EdgeS002G022082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6b2aae4bea7c73ce : q11EdgeS002G022082P06AtanP5 = N3.frac (1213590953445939522345371601841304607308698736872437977917791196240203759368957950617987136468214706872649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G022082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P06AtanP5_exact : (q11EdgeS002G022082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G022082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G022082P06AtanP5 = N3.frac (1213590953445939522345371601841304607308698736872437977917791196240203759368957950617987136468214706872649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6b2aae4bea7c73ce
  have hBridge2 : q11EdgeS002G022082P06AtanP4 = N3.frac (1167502621283674499368262860998863974964117773661208845657613424863377389805529282081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_18c26313c4002b75
  have hBridge3 : q11EdgeS002G022082P06AtanDown = N3.frac (-32240905677) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32240905677 : Int) * (-32240905677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1039475998873210828329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P06AtanDown ^ 2) = (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) := pow_two q11EdgeS002G022082P06AtanDown
  have hBridge10 : (q11EdgeS002G022082P06AtanDown ^ 2) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1167502621283674499368262860998863974964117773661208845657613424863377389805529282081 : Int) * (1039475998873210828329 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1213590953445939522345371601841304607308698736872437977917791196240203759368957950617987136468214706872649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P06AtanP4 * (q11EdgeS002G022082P06AtanDown ^ 2)) = N3.frac (1213590953445939522345371601841304607308698736872437977917791196240203759368957950617987136468214706872649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1213590953445939522345371601841304607308698736872437977917791196240203759368957950617987136468214706872649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1213590953445939522345371601841304607308698736872437977917791196240203759368957950617987136468214706872649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P06AtanP4 * (q11EdgeS002G022082P06AtanDown ^ 2)) = q11EdgeS002G022082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P06AtanDown ^ 2) 4 q11EdgeS002G022082P06AtanP4 q11EdgeS002G022082P06AtanP5 q11EdgeS002G022082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5c396150c9de2af3 : q11EdgeS002G022082P06AtanP6 = N3.frac (1261498668556710285748708173733689285567366891345849757220695547174671911628371531108974461820162502586800805946787762404473521) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G022082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P06AtanP6_exact : (q11EdgeS002G022082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G022082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G022082P06AtanP6 = N3.frac (1261498668556710285748708173733689285567366891345849757220695547174671911628371531108974461820162502586800805946787762404473521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5c396150c9de2af3
  have hBridge2 : q11EdgeS002G022082P06AtanP5 = N3.frac (1213590953445939522345371601841304607308698736872437977917791196240203759368957950617987136468214706872649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6b2aae4bea7c73ce
  have hBridge3 : q11EdgeS002G022082P06AtanDown = N3.frac (-32240905677) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32240905677 : Int) * (-32240905677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1039475998873210828329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P06AtanDown ^ 2) = (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanDown) := pow_two q11EdgeS002G022082P06AtanDown
  have hBridge10 : (q11EdgeS002G022082P06AtanDown ^ 2) = N3.frac (1039475998873210828329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1213590953445939522345371601841304607308698736872437977917791196240203759368957950617987136468214706872649 : Int) * (1039475998873210828329 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1261498668556710285748708173733689285567366891345849757220695547174671911628371531108974461820162502586800805946787762404473521 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P06AtanP5 * (q11EdgeS002G022082P06AtanDown ^ 2)) = N3.frac (1261498668556710285748708173733689285567366891345849757220695547174671911628371531108974461820162502586800805946787762404473521) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1261498668556710285748708173733689285567366891345849757220695547174671911628371531108974461820162502586800805946787762404473521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1261498668556710285748708173733689285567366891345849757220695547174671911628371531108974461820162502586800805946787762404473521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P06AtanP5 * (q11EdgeS002G022082P06AtanDown ^ 2)) = q11EdgeS002G022082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P06AtanDown ^ 2) 5 q11EdgeS002G022082P06AtanP5 q11EdgeS002G022082P06AtanP6 q11EdgeS002G022082P06AtanP5_exact hBridge19
def q11EdgeS002G022082P06AtanSeries : QI := ⟨((-29888872393590946502356920280462988681893068949019575536789953658310090056901047557029927466554849229742202641034748667706261128906588397859299666835517 : Rat) / (5005 * 2 ^ 494)), ((-29888872393326808190310411035105084620233844296592050831237278565042589454296734954532845507126074394417125709037635965552259113795726795780299909613507 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G022082P06AtanShifted : QI := ⟨((3130251163478794125454238291179146962737556065068640565701201598702785262744092694216463675100350575251559992783652007991472569467031356124012688851019593028564041299 : Rat) / (477313995361328125 * 2 ^ 494)), ((3130251163503984317920829935001259999943822001295196045271023839845193987036316972002562907394690085685213671188933184485439900928955698702450984573374471192592892333 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS002G022082P06AtanPositive : QI := ⟨((35217676861259045048766058315815599233649841926173670988263195568641452350911100745190348445484594652959208797019427974962106262371273902705765326263190599727074655827 : Rat) / (477313995361328125 * 2 ^ 494)), ((35217676861284235241354715205687177435840989847830810822210140729346659361219341277530549127410128905023347882032777724234627764069625121437263911972067648734525243821 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS002G022082P06AtanValue : QI := ⟨((1586128995165 : Rat) / 1099511627776), ((1586128995167 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4a9856202b0734fc : q11EdgeS002G022082P06AtanSeries.lo = N3.frac (-29888872393590946502356920280462988681893068949019575536789953658310090056901047557029927466554849229742202641034748667706261128906588397859299666835517) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G022082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e859ac80ec14019 : q11EdgeS002G022082P06AtanSeries.hi = N3.frac (-29888872393326808190310411035105084620233844296592050831237278565042589454296734954532845507126074394417125709037635965552259113795726795780299909613507) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G022082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P06AtanSeries_exact : atser q11EdgeS002G022082P06AtanRatio = q11EdgeS002G022082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G022082P06AtanRatio q11EdgeS002G022082P06AtanDown q11EdgeS002G022082P06AtanUp q11EdgeS002G022082P06AtanH0 q11EdgeS002G022082P06AtanP6 q11EdgeS002G022082P06AtanSeries
    q11EdgeS002G022082P06AtanDown_exact q11EdgeS002G022082P06AtanUp_exact q11EdgeS002G022082P06AtanH0_exact q11EdgeS002G022082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P06AtanDown = N3.frac (-32240905677) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G022082P06AtanUp = N3.frac (-128963622707) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G022082P06AtanH0 = N3.frac (943798483262703102076169216438517939590683365684716195110882975660135976209705317559728784344220738358642337774793477) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d139bb2a51c1fe53
  have hBridge7 : q11EdgeS002G022082P06AtanP6 = N3.frac (1261498668556710285748708173733689285567366891345849757220695547174671911628371531108974461820162502586800805946787762404473521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5c396150c9de2af3
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-32240905677 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32240905676 rfl
  have hBridge11 : q11EdgeS002G022082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-32240905677 : Int) * (943798483262703102076169216438517939590683365684716195110882975660135976209705317559728784344220738358642337774793477 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-30428917876968473926093074576685254760015606381013833367084306574443530817971425115408547549743895125488283409975890560111868929 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanH0) = N3.frac (-30428917876968473926093074576685254760015606381013833367084306574443530817971425115408547549743895125488283409975890560111868929) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G022082P06AtanDown) = N3.frac (32240905677) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-32240905677) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (32240905677 : Int) * (1261498668556710285748708173733689285567366891345849757220695547174671911628371531108974461820162502586800805946787762404473521 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (40671859584597982048239817553946805173202993373134249607965794808792500946231606011596516831745696982713313289717964928820517513405078717 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G022082P06AtanDown) * q11EdgeS002G022082P06AtanP6) = N3.frac (40671859584597982048239817553946805173202993373134249607965794808792500946231606011596516831745696982713313289717964928820517513405078717) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (40671859584597982048239817553946805173202993373134249607965794808792500946231606011596516831745696982713313289717964928820517513405078717 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (40671859584597982048239817553946805173202993373134249607965794808792500946231606011596516831745696982713313289717964928820517513405078717 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G022082P06AtanDown) * q11EdgeS002G022082P06AtanP6) / (13 : Rat)) = N3.frac (40671859584597982048239817553946805173202993373134249607965794808792500946231606011596516831745696982713313289717964928820517513405078717) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-30428917876968473926093074576685254760015606381013833367084306574443530817971425115408547549743895125488283409975890560111868929 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (40671859584597982048239817553946805173202993373134249607965794808792500946231606011596516831745696982713313289717964928820517513405078717 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-29888872393590946502356920280462988681893068949019575536789953658310090056901047557029927466554849229742202641034748667706261128906588397859299666835517 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanH0) - (((-q11EdgeS002G022082P06AtanDown) * q11EdgeS002G022082P06AtanP6) / (13 : Rat))) = N3.frac (-29888872393590946502356920280462988681893068949019575536789953658310090056901047557029927466554849229742202641034748667706261128906588397859299666835517) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-30428917876968473926093074576685254760015606381013833367084306574443530817971425115408547549743895125488283409975890560111868929 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (40671859584597982048239817553946805173202993373134249607965794808792500946231606011596516831745696982713313289717964928820517513405078717 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-29888872393559629170476779834285844022376529909036209231892640286111956394898277331301329129925919911781758454358059416473178295911396599373977756223427 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanH0) + (((-q11EdgeS002G022082P06AtanDown) * q11EdgeS002G022082P06AtanP6) / (13 : Rat))) = N3.frac (-29888872393559629170476779834285844022376529909036209231892640286111956394898277331301329129925919911781758454358059416473178295911396599373977756223427) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-128963622707 : Int) * 274877906944 - (-32240905677 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS002G022082P06AtanUp - q11EdgeS002G022082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-29888872393559629170476779834285844022376529909036209231892640286111956394898277331301329129925919911781758454358059416473178295911396599373977756223427 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-29888872393326808190310411035105084620233844296592050831237278565042589454296734954532845507126074394417125709037635965552259113795726795780299909613507 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanH0) + (((-q11EdgeS002G022082P06AtanDown) * q11EdgeS002G022082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G022082P06AtanUp - q11EdgeS002G022082P06AtanDown)) = N3.frac (-29888872393326808190310411035105084620233844296592050831237278565042589454296734954532845507126074394417125709037635965552259113795726795780299909613507) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G022082P06AtanSeries.lo = N3.frac (-29888872393590946502356920280462988681893068949019575536789953658310090056901047557029927466554849229742202641034748667706261128906588397859299666835517) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a9856202b0734fc
  have hBridge53 : q11EdgeS002G022082P06AtanSeries.hi = N3.frac (-29888872393326808190310411035105084620233844296592050831237278565042589454296734954532845507126074394417125709037635965552259113795726795780299909613507) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8e859ac80ec14019
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-29888872393590946502356920280462988681893068949019575536789953658310090056901047557029927466554849229742202641034748667706261128906588397859299666835517 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-29888872393590946502356920280462988681893068949019575536789953658310090056901047557029927466554849229742202641034748667706261128906588397859299666835517 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanH0) - (((-q11EdgeS002G022082P06AtanDown) * q11EdgeS002G022082P06AtanP6) / (13 : Rat))) = q11EdgeS002G022082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-29888872393326808190310411035105084620233844296592050831237278565042589454296734954532845507126074394417125709037635965552259113795726795780299909613507 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-29888872393326808190310411035105084620233844296592050831237278565042589454296734954532845507126074394417125709037635965552259113795726795780299909613507 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G022082P06AtanDown * q11EdgeS002G022082P06AtanH0) + (((-q11EdgeS002G022082P06AtanDown) * q11EdgeS002G022082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G022082P06AtanUp - q11EdgeS002G022082P06AtanDown)) = q11EdgeS002G022082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3e31f6050bce6f24 : q11EdgeS002G022082P06AtanShifted.lo = N3.frac (3130251163478794125454238291179146962737556065068640565701201598702785262744092694216463675100350575251559992783652007991472569467031356124012688851019593028564041299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G022082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a86121100c5bfe20 : q11EdgeS002G022082P06AtanShifted.hi = N3.frac (3130251163503984317920829935001259999943822001295196045271023839845193987036316972002562907394690085685213671188933184485439900928955698702450984573374471192592892333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G022082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P06AtanShifted_exact : atanS q11EdgeS002G022082P06AtanReduced = q11EdgeS002G022082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G022082P06AtanReduced q11EdgeS002G022082P06AtanRatio q11EdgeS002G022082P06AtanIndex q11EdgeS002G022082P06AtanSeries q11EdgeS002G022082P06AtanShifted
    q11EdgeS002G022082P06AtanIndex_exact q11EdgeS002G022082P06AtanRatio_exact q11EdgeS002G022082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G022082P06AtanSeries.lo = N3.frac (-29888872393590946502356920280462988681893068949019575536789953658310090056901047557029927466554849229742202641034748667706261128906588397859299666835517) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a9856202b0734fc
  have hBridge9 : q11EdgeS002G022082P06AtanSeries.hi = N3.frac (-29888872393326808190310411035105084620233844296592050831237278565042589454296734954532845507126074394417125709037635965552259113795726795780299909613507) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8e859ac80ec14019
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-29888872393590946502356920280462988681893068949019575536789953658310090056901047557029927466554849229742202641034748667706261128906588397859299666835517 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (3130251163478794125454238291179146962737556065068640565701201598702785262744092694216463675100350575251559992783652007991472569467031356124012688851019593028564041299 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G022082P06AtanSeries.lo) = N3.frac (3130251163478794125454238291179146962737556065068640565701201598702785262744092694216463675100350575251559992783652007991472569467031356124012688851019593028564041299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-29888872393326808190310411035105084620233844296592050831237278565042589454296734954532845507126074394417125709037635965552259113795726795780299909613507 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (3130251163503984317920829935001259999943822001295196045271023839845193987036316972002562907394690085685213671188933184485439900928955698702450984573374471192592892333 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G022082P06AtanSeries.hi) = N3.frac (3130251163503984317920829935001259999943822001295196045271023839845193987036316972002562907394690085685213671188933184485439900928955698702450984573374471192592892333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G022082P06AtanShifted.lo = N3.frac (3130251163478794125454238291179146962737556065068640565701201598702785262744092694216463675100350575251559992783652007991472569467031356124012688851019593028564041299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3e31f6050bce6f24
  have hBridge21 : q11EdgeS002G022082P06AtanShifted.hi = N3.frac (3130251163503984317920829935001259999943822001295196045271023839845193987036316972002562907394690085685213671188933184485439900928955698702450984573374471192592892333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a86121100c5bfe20
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (3130251163478794125454238291179146962737556065068640565701201598702785262744092694216463675100350575251559992783652007991472569467031356124012688851019593028564041299 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3130251163478794125454238291179146962737556065068640565701201598702785262744092694216463675100350575251559992783652007991472569467031356124012688851019593028564041299 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G022082P06AtanSeries.lo) = q11EdgeS002G022082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (3130251163503984317920829935001259999943822001295196045271023839845193987036316972002562907394690085685213671188933184485439900928955698702450984573374471192592892333 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3130251163503984317920829935001259999943822001295196045271023839845193987036316972002562907394690085685213671188933184485439900928955698702450984573374471192592892333 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G022082P06AtanSeries.hi) = q11EdgeS002G022082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G022082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_21ae623e5600d68e : q11EdgeS002G022082P06AtanPositive.lo = N3.frac (35217676861259045048766058315815599233649841926173670988263195568641452350911100745190348445484594652959208797019427974962106262371273902705765326263190599727074655827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G022082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0338b3f8b6ccb79e : q11EdgeS002G022082P06AtanPositive.hi = N3.frac (35217676861284235241354715205687177435840989847830810822210140729346659361219341277530549127410128905023347882032777724234627764069625121437263911972067648734525243821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G022082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P06AtanPositive_exact : atanP q11EdgeS002G022082P06AtanMagnitude = q11EdgeS002G022082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G022082P06AtanMagnitude q11EdgeS002G022082P06AtanReduced q11EdgeS002G022082P06AtanShifted q11EdgeS002G022082P06AtanPositive
    q11EdgeS002G022082P06AtanReduced_exact q11EdgeS002G022082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P06AtanMagnitude = N3.frac (2332102883120379487363) (300672729150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (300672729150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300672729149999999999 rfl
  have hInt7 : (1 : Int) * 300672729150000000000 < (2332102883120379487363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2031430153970379487362 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G022082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G022082P06AtanShifted.lo = N3.frac (3130251163478794125454238291179146962737556065068640565701201598702785262744092694216463675100350575251559992783652007991472569467031356124012688851019593028564041299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3e31f6050bce6f24
  have hBridge24 : q11EdgeS002G022082P06AtanShifted.hi = N3.frac (3130251163503984317920829935001259999943822001295196045271023839845193987036316972002562907394690085685213671188933184485439900928955698702450984573374471192592892333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a86121100c5bfe20
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (3130251163503984317920829935001259999943822001295196045271023839845193987036316972002562907394690085685213671188933184485439900928955698702450984573374471192592892333 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (35217676861259045048766058315815599233649841926173670988263195568641452350911100745190348445484594652959208797019427974962106262371273902705765326263190599727074655827 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082P06AtanShifted.hi) = N3.frac (35217676861259045048766058315815599233649841926173670988263195568641452350911100745190348445484594652959208797019427974962106262371273902705765326263190599727074655827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (3130251163478794125454238291179146962737556065068640565701201598702785262744092694216463675100350575251559992783652007991472569467031356124012688851019593028564041299 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (35217676861284235241354715205687177435840989847830810822210140729346659361219341277530549127410128905023347882032777724234627764069625121437263911972067648734525243821 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082P06AtanShifted.lo) = N3.frac (35217676861284235241354715205687177435840989847830810822210140729346659361219341277530549127410128905023347882032777724234627764069625121437263911972067648734525243821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G022082P06AtanPositive.lo = N3.frac (35217676861259045048766058315815599233649841926173670988263195568641452350911100745190348445484594652959208797019427974962106262371273902705765326263190599727074655827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_21ae623e5600d68e
  have hBridge46 : q11EdgeS002G022082P06AtanPositive.hi = N3.frac (35217676861284235241354715205687177435840989847830810822210140729346659361219341277530549127410128905023347882032777724234627764069625121437263911972067648734525243821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0338b3f8b6ccb79e
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (35217676861259045048766058315815599233649841926173670988263195568641452350911100745190348445484594652959208797019427974962106262371273902705765326263190599727074655827 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (35217676861259045048766058315815599233649841926173670988263195568641452350911100745190348445484594652959208797019427974962106262371273902705765326263190599727074655827 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082P06AtanShifted.hi) = q11EdgeS002G022082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (35217676861284235241354715205687177435840989847830810822210140729346659361219341277530549127410128905023347882032777724234627764069625121437263911972067648734525243821 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (35217676861284235241354715205687177435840989847830810822210140729346659361219341277530549127410128905023347882032777724234627764069625121437263911972067648734525243821 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082P06AtanShifted.lo) = q11EdgeS002G022082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G022082P06AtanValue_exact : atanI q11EdgeS002G022082P06AtanArgument = q11EdgeS002G022082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G022082P06AtanArgument q11EdgeS002G022082P06AtanMagnitude q11EdgeS002G022082P06AtanPositive q11EdgeS002G022082P06AtanValue
    q11EdgeS002G022082P06AtanMagnitude_exact q11EdgeS002G022082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P06AtanArgument = N3.frac (2332102883120379487363) (300672729150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (300672729150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300672729149999999999 rfl
  have hInt7 : (0 : Int) * 300672729150000000000 ≤ (2332102883120379487363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2332102883120379487363 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G022082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082P06AtanPositive.lo = N3.frac (35217676861259045048766058315815599233649841926173670988263195568641452350911100745190348445484594652959208797019427974962106262371273902705765326263190599727074655827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_21ae623e5600d68e
  have hBridge10 : q11EdgeS002G022082P06AtanPositive.hi = N3.frac (35217676861284235241354715205687177435840989847830810822210140729346659361219341277530549127410128905023347882032777724234627764069625121437263911972067648734525243821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0338b3f8b6ccb79e
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1586128995165 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (35217676861259045048766058315815599233649841926173670988263195568641452350911100745190348445484594652959208797019427974962106262371273902705765326263190599727074655827 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10769529743720885617164225051946675885830904745106164347635728659651260853444279368946599473965860015067719316293129260138259852568245722752060017257516167019733450752 rfl
  have hInt13 : (35217676861259045048766058315815599233649841926173670988263195568641452350911100745190348445484594652959208797019427974962106262371273902705765326263190599727074655827 : Int) * 1099511627776 < ((1586128995165 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13643519466172147379812172034170194989593679167453492855567522251169029072794668957150481847647854540643114730992245970473798144736188445932287374742483832980266549247 rfl
  have hBridge14 : (rdn q11EdgeS002G022082P06AtanPositive.lo) = N3.frac (1586128995165) 1099511627776 := root129_rdn_cert (1586128995165 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1586128995167 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (35217676861284235241354715205687177435840989847830810822210140729346659361219341277530549127410128905023347882032777724234627764069625121437263911972067648734525243821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14053390190972920796444344655098506249647463028002523614020549731890930147120153429298905657836398778448314782039342189840298898087243410676967632486837324190995972095 rfl
  have hInt17 : (35217676861284235241354715205687177435840989847830810822210140729346659361219341277530549127410128905023347882032777724234627764069625121437263911972067648734525243821 : Int) * 1099511627776 ≤ (1586128995167 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10359659018920112200532052431018364625777120884557133589182701178929359779118794896798175663777315777262519265246033040771759099217190758007379759513162675809004027904 rfl
  have hBridge18 : (rup q11EdgeS002G022082P06AtanPositive.hi) = N3.frac (1586128995167) 1099511627776 := root129_rup_cert (1586128995167 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G022082P06AtanValue.lo = N3.frac (1586128995165) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G022082P06AtanValue.hi = N3.frac (1586128995167) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1586128995165 : Int) * 1099511627776 = (1586128995165 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G022082P06AtanPositive.lo) = q11EdgeS002G022082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1586128995167 : Int) * 1099511627776 = (1586128995167 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G022082P06AtanPositive.hi) = q11EdgeS002G022082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G022082P06 : EV := ⟨⟨((-45489282653 : Rat) / 68719476736), ((-727828522445 : Rat) / 1099511627776)⟩, ⟨((743271373893 : Rat) / 2199023255552), ((743271373895 : Rat) / 2199023255552)⟩, ⟨((1586128995165 : Rat) / 1099511627776), ((1586128995167 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G022082P06AtU_exact : edge q11EdgeS002G022082P06U q11EdgeS002G022082Y = q11EdgeS002G022082P06 := by
  refine q11Edge082_exact q11EdgeS002G022082P06U q11EdgeS002G022082Y q11EdgeS002G022082P06LogArgument q11EdgeS002G022082P06AtanArgument q11EdgeS002G022082P06LogValue q11EdgeS002G022082P06AtanValue q11EdgeS002G022082P06
    q11EdgeS002G022082P06LogArgument_exact q11EdgeS002G022082P06AtanArgument_exact q11EdgeS002G022082P06LogValue_exact q11EdgeS002G022082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P06U = N3.frac (6996308649361138462089) (5031030560458060805000) := rfl
  have hBridge5 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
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
  have hInt17 : 0 < (5031030560458060805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5031030560458060804999 rfl
  have hInt18 : (0 : Int) * 5031030560458060805000 ≤ (6996308649361138462089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6996308649361138462089 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G022082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006206112091612161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006206112091612160 rfl
  have hInt22 : (0 : Int) * 1006206112091612161 ≤ (180403637490000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180403637490000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G022082P06LogValue.lo = N3.frac (743271373893) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G022082P06LogValue.hi = N3.frac (743271373895) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (743271373893 : Int) * (2199023255552 : Int) = (743271373893 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P06LogValue.lo) = N3.frac (743271373893) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (743271373895 : Int) * (2199023255552 : Int) = (743271373895 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P06LogValue.hi) = N3.frac (743271373895) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G022082P06AtanValue.lo = N3.frac (1586128995165) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G022082P06AtanValue.hi = N3.frac (1586128995167) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((743271373893 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1455751881659 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1455751881659) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6996308649361138462089 : Int) * (-1455751881659 : Int) * (11063353201840088031771869839360000 : Int) = (-10184889480974614164416499185925651 : Int) * 5031030560458060805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10184889480974614164416499185925651) (11063353201840088031771869839360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (180403637490000000 : Int) * (1586128995165 : Int) * (8643244688937568774821773312 : Int) = (2235495627000973615123828125 : Int) * 1006206112091612161 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G022082Y * q11EdgeS002G022082P06AtanValue.lo) = N3.frac (2235495627000973615123828125) (8643244688937568774821773312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10184889480974614164416499185925651 : Int) * 8643244688937568774821773312 + (2235495627000973615123828125 : Int) * 11063353201840088031771869839360000) * (11063353201840088031771869839360000 : Int) = (-7323455078413367937057999185925651 : Int) * 11063353201840088031771869839360000 * 8643244688937568774821773312 := rfl
  have hBridge57 : ((q11EdgeS002G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P06AtanValue.lo)) = N3.frac (-7323455078413367937057999185925651) (11063353201840088031771869839360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((743271373895 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1455751881657 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1455751881657) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6996308649361138462089 : Int) * (-1455751881657 : Int) * (11063353201840088031771869839360000 : Int) = (-10184889480960621547117776909001473 : Int) * 5031030560458060805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10184889480960621547117776909001473) (11063353201840088031771869839360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (180403637490000000 : Int) * (1586128995167 : Int) * (8643244688937568774821773312 : Int) = (2235495627003792421959609375 : Int) * 1006206112091612161 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G022082Y * q11EdgeS002G022082P06AtanValue.hi) = N3.frac (2235495627003792421959609375) (8643244688937568774821773312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10184889480960621547117776909001473 : Int) * 8643244688937568774821773312 + (2235495627003792421959609375 : Int) * 11063353201840088031771869839360000) * (11063353201840088031771869839360000 : Int) = (-7323455078395767247009476909001473 : Int) * 11063353201840088031771869839360000 * 8643244688937568774821773312 := rfl
  have hBridge77 : ((q11EdgeS002G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P06AtanValue.hi)) = N3.frac (-7323455078395767247009476909001473) (11063353201840088031771869839360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11063353201840088031771869839360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-727828522448 : Int) * 11063353201840088031771869839360000 ≤ (-7323455078413367937057999185925651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4925287065720707152768513630797824 rfl
  have hInt80 : (-7323455078413367937057999185925651 : Int) * 1099511627776 < ((-727828522448 : Int)+1) * 11063353201840088031771869839360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6138066136119380879003356208562175 rfl
  have hBridge81 : (rdn ((q11EdgeS002G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P06AtanValue.lo))) = N3.frac (-727828522448) 1099511627776 := root129_rdn_cert (-727828522448 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11063353201840088031771869839360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-727828522445 : Int)-1) * 11063353201840088031771869839360000 < (-7323455078395767247009476909001473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2150744027272104213525569262845951 rfl
  have hInt84 : (-7323455078395767247009476909001473 : Int) * 1099511627776 ≤ (-727828522445 : Int) * 11063353201840088031771869839360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8912609174567983818246300576514048 rfl
  have hBridge85 : (rup ((q11EdgeS002G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P06AtanValue.hi))) = N3.frac (-727828522445) 1099511627776 := root129_rup_cert (-727828522445 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G022082P06.g.lo = N3.frac (-45489282653) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-727828522448 : Int) * 68719476736 = (-45489282653 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P06AtanValue.lo))) = q11EdgeS002G022082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G022082P06.g.hi = N3.frac (-727828522445) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-727828522445 : Int) * 1099511627776 = (-727828522445 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P06AtanValue.hi))) = q11EdgeS002G022082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G022082P06.l.lo = N3.frac (743271373893) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (743271373893 : Int) * 2199023255552 = (743271373893 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P06LogValue.lo) = q11EdgeS002G022082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G022082P06.l.hi = N3.frac (743271373895) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (743271373895 : Int) * 2199023255552 = (743271373895 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P06LogValue.hi) = q11EdgeS002G022082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G022082P06.a.lo = N3.frac (1586128995165) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1586128995165 : Int) * 1099511627776 = (1586128995165 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G022082P06AtanValue.lo = q11EdgeS002G022082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G022082P06.a.hi = N3.frac (1586128995167) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1586128995167 : Int) * 1099511627776 = (1586128995167 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G022082P06AtanValue.hi = q11EdgeS002G022082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G022082P06_exact : edge (q11EdgeS002G022082X - pinnedEdge 6) q11EdgeS002G022082Y = q11EdgeS002G022082P06 := by
  rw [q11EdgeS002G022082P06U_exact]
  exact q11EdgeS002G022082P06AtU_exact

end Li2Lean.P0.Q11Data
end
