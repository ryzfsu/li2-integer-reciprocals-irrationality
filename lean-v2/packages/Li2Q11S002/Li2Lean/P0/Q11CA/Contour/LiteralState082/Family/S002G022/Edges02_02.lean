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
def q11EdgeS002G022082P02U : Rat := ((9511823929590168864589 : Rat) / 5031030560458060805000)
def q11EdgeS002G022082P02LogArgument : Rat := ((91288431278014745035547621189092269418138921 : Rat) / 25311268500262949416796221301077248025000000)
def q11EdgeS002G022082P02AtanArgument : Rat := ((9511823929590168864589 : Rat) / 902018187450000000000)
theorem q11EdgeS002G022082P02U_exact : q11EdgeS002G022082X - pinnedEdge 2 = q11EdgeS002G022082P02U := by
  have hBridge1 : q11EdgeS002G022082X = N3.frac (12027339209819199267089) (5031030560458060805000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027339209819199267089 : Int) * 32 - (16 : Int) * 5031030560458060805000) * (5031030560458060805000 : Int) = (9511823929590168864589 : Int) * 5031030560458060805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G022082X - pinnedEdge 2) = N3.frac (9511823929590168864589) (5031030560458060805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G022082P02U = N3.frac (9511823929590168864589) (5031030560458060805000) := rfl
  have hInt9 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9511823929590168864589 : Int) * 5031030560458060805000 = (9511823929590168864589 : Int) * 5031030560458060805000 := rfl
  have hBridge12 : (q11EdgeS002G022082X - pinnedEdge 2) = q11EdgeS002G022082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G022082P02LogArgument_exact : q11EdgeS002G022082P02U ^ 2 + q11EdgeS002G022082Y ^ 2 = q11EdgeS002G022082P02LogArgument := by
  have hBridge1 : q11EdgeS002G022082P02U = N3.frac (9511823929590168864589) (5031030560458060805000) := rfl
  have hInt2 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9511823929590168864589 : Int) * (9511823929590168864589 : Int) * (25311268500262949416796221301077248025000000 : Int) = (90474794467524161698045121189092269418138921 : Int) * 5031030560458060805000 * 5031030560458060805000 := rfl
  have hBridge6 : (q11EdgeS002G022082P02U * q11EdgeS002G022082P02U) = N3.frac (90474794467524161698045121189092269418138921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P02U ^ 2) = (q11EdgeS002G022082P02U * q11EdgeS002G022082P02U) := pow_two q11EdgeS002G022082P02U
  have hBridge8 : (q11EdgeS002G022082P02U ^ 2) = N3.frac (90474794467524161698045121189092269418138921) (25311268500262949416796221301077248025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90474794467524161698045121189092269418138921 : Int) * 1012450740010517976671848852043089921 + (32545472419623333500100000000000000 : Int) * 25311268500262949416796221301077248025000000) * (25311268500262949416796221301077248025000000 : Int) = (91288431278014745035547621189092269418138921 : Int) * 25311268500262949416796221301077248025000000 * 1012450740010517976671848852043089921 := rfl
  have hBridge21 : ((q11EdgeS002G022082P02U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = N3.frac (91288431278014745035547621189092269418138921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G022082P02LogArgument = N3.frac (91288431278014745035547621189092269418138921) (25311268500262949416796221301077248025000000) := rfl
  have hInt23 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91288431278014745035547621189092269418138921 : Int) * 25311268500262949416796221301077248025000000 = (91288431278014745035547621189092269418138921 : Int) * 25311268500262949416796221301077248025000000 := rfl
  have hBridge26 : ((q11EdgeS002G022082P02U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = q11EdgeS002G022082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G022082P02AtanArgument_exact : q11EdgeS002G022082P02U / q11EdgeS002G022082Y = q11EdgeS002G022082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G022082P02U = N3.frac (9511823929590168864589) (5031030560458060805000) := rfl
  have hBridge2 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (180403637490000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9511823929590168864589 : Int) * 1006206112091612161 * (902018187450000000000 : Int) = (9511823929590168864589 : Int) * 5031030560458060805000 * (180403637490000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G022082P02U / q11EdgeS002G022082Y) = N3.frac (9511823929590168864589) (902018187450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G022082P02AtanArgument = N3.frac (9511823929590168864589) (902018187450000000000) := rfl
  have hInt10 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9511823929590168864589 : Int) * 902018187450000000000 = (9511823929590168864589 : Int) * 902018187450000000000 := rfl
  have hBridge13 : (q11EdgeS002G022082P02U / q11EdgeS002G022082Y) = q11EdgeS002G022082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G022082P02LogK : Int := 2
def q11EdgeS002G022082P02LogDown : Rat := ((991383459017 : Rat) / 1099511627776)
def q11EdgeS002G022082P02LogUp : Rat := ((495691729509 : Rat) / 549755813888)
def q11EdgeS002G022082P02LogY : Rat := ((-108128168759 : Rat) / 2090895086793)
theorem q11EdgeS002G022082P02LogK_exact : logRed q11EdgeS002G022082P02LogArgument = q11EdgeS002G022082P02LogK := by
  have hBridge1 : q11EdgeS002G022082P02LogArgument = N3.frac (91288431278014745035547621189092269418138921) (25311268500262949416796221301077248025000000) := rfl
  have hInt2 : (25311268500262949416796221301077248025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3291630314463515705697545254846947642900519 : Int) * 91288431278014745035547621189092269418138921 + (11871699269098704466141268031619386614349733 : Int) * 25311268500262949416796221301077248025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G022082P02LogArgument.num = (91288431278014745035547621189092269418138921 : Int) ∧ q11EdgeS002G022082P02LogArgument.den = (25311268500262949416796221301077248025000000 : Nat) := N3.canonical hInt2 (-3291630314463515705697545254846947642900519) (11871699269098704466141268031619386614349733) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91288431278014745035547621189092269418138921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91288431278014745035547621189092269418138921 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91288431278014745035547621189092269418138921 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25311268500262949416796221301077248025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25311268500262949416796221301077248025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25311268500262949416796221301077248025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101245074001051797667184885204308992100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91288431278014745035547621189092269418138921 : Int) * 1 * (101245074001051797667184885204308992100000000 : Int) = (91288431278014745035547621189092269418138921 : Int) * 25311268500262949416796221301077248025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G022082P02LogArgument / pow2z (2 : Int)) = N3.frac (91288431278014745035547621189092269418138921) (101245074001051797667184885204308992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101245074001051797667184885204308992100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101245074001051797667184885204308992099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91288431278014745035547621189092269418138921 : Int) * 3 ≤ (4 : Int) * 101245074001051797667184885204308992100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131115002170162955562096677249959160145583237 rfl
  have hBridge42 : (q11EdgeS002G022082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101245074001051797667184885204308992100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101245074001051797667184885204308992099999999 rfl
  have hInt45 : (2 : Int) * 101245074001051797667184885204308992100000000 ≤ (91288431278014745035547621189092269418138921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71375145831940639772273093158658824054416763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G022082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G022082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G022082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91288431278014745035547621189092269418138921 : Int) - (Nat.log2 25311268500262949416796221301077248025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G022082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G022082P02LogDown_exact : rdn (q11EdgeS002G022082P02LogArgument / pow2z q11EdgeS002G022082P02LogK) = q11EdgeS002G022082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G022082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G022082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P02LogArgument = N3.frac (91288431278014745035547621189092269418138921) (25311268500262949416796221301077248025000000) := rfl
  have hInt10 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101245074001051797667184885204308992100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91288431278014745035547621189092269418138921 : Int) * 1 * (101245074001051797667184885204308992100000000 : Int) = (91288431278014745035547621189092269418138921 : Int) * 25311268500262949416796221301077248025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P02LogArgument / pow2z q11EdgeS002G022082P02LogK) = N3.frac (91288431278014745035547621189092269418138921) (101245074001051797667184885204308992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101245074001051797667184885204308992100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (991383459017 : Int) * 101245074001051797667184885204308992100000000 ≤ (91288431278014745035547621189092269418138921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12637248284817110475556502420942643510269696 rfl
  have hInt18 : (91288431278014745035547621189092269418138921 : Int) * 1099511627776 < ((991383459017 : Int)+1) * 101245074001051797667184885204308992100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88607825716234687191628382783366348589730303 rfl
  have hBridge19 : (rdn (q11EdgeS002G022082P02LogArgument / pow2z q11EdgeS002G022082P02LogK)) = N3.frac (991383459017) 1099511627776 := root129_rdn_cert (991383459017 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082P02LogDown = N3.frac (991383459017) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (991383459017 : Int) * 1099511627776 = (991383459017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G022082P02LogArgument / pow2z q11EdgeS002G022082P02LogK)) = q11EdgeS002G022082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082P02LogUp_exact : rup (q11EdgeS002G022082P02LogArgument / pow2z q11EdgeS002G022082P02LogK) = q11EdgeS002G022082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G022082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G022082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P02LogArgument = N3.frac (91288431278014745035547621189092269418138921) (25311268500262949416796221301077248025000000) := rfl
  have hInt10 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101245074001051797667184885204308992100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91288431278014745035547621189092269418138921 : Int) * 1 * (101245074001051797667184885204308992100000000 : Int) = (91288431278014745035547621189092269418138921 : Int) * 25311268500262949416796221301077248025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P02LogArgument / pow2z q11EdgeS002G022082P02LogK) = N3.frac (91288431278014745035547621189092269418138921) (101245074001051797667184885204308992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101245074001051797667184885204308992100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((991383459018 : Int)-1) * 101245074001051797667184885204308992100000000 < (91288431278014745035547621189092269418138921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12637248284817110475556502420942643510269695 rfl
  have hInt18 : (91288431278014745035547621189092269418138921 : Int) * 1099511627776 ≤ (991383459018 : Int) * 101245074001051797667184885204308992100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88607825716234687191628382783366348589730304 rfl
  have hBridge19 : (rup (q11EdgeS002G022082P02LogArgument / pow2z q11EdgeS002G022082P02LogK)) = N3.frac (991383459018) 1099511627776 := root129_rup_cert (991383459018 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082P02LogUp = N3.frac (495691729509) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (991383459018 : Int) * 549755813888 = (495691729509 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G022082P02LogArgument / pow2z q11EdgeS002G022082P02LogK)) = q11EdgeS002G022082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082P02LogY_exact : logCoordinate q11EdgeS002G022082P02LogDown = q11EdgeS002G022082P02LogY := by
  have hBridge1 : q11EdgeS002G022082P02LogDown = N3.frac (991383459017) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((991383459017 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-108128168759 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G022082P02LogDown - (1 : Rat)) = N3.frac (-108128168759) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((991383459017 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2090895086793 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G022082P02LogDown + (1 : Rat)) = N3.frac (2090895086793) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-108128168759 : Int) * 1099511627776 * (2090895086793 : Int) = (-108128168759 : Int) * 1099511627776 * (2090895086793 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G022082P02LogDown - (1 : Rat)) / (q11EdgeS002G022082P02LogDown + (1 : Rat))) = N3.frac (-108128168759) (2090895086793) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G022082P02LogDown = ((q11EdgeS002G022082P02LogDown - (1 : Rat)) / (q11EdgeS002G022082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G022082P02LogDown = N3.frac (-108128168759) (2090895086793) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G022082P02LogY = N3.frac (-108128168759) (2090895086793) := rfl
  have hInt23 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-108128168759 : Int) * 2090895086793 = (-108128168759 : Int) * 2090895086793 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G022082P02LogDown = q11EdgeS002G022082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G022082P02LogH0 : Rat := ((205139594452033585221759332150027561204405734692200157375784502388480422053085777292932182342206391672825684820514765853353796 : Rat) / 204956594282831740049895388702837251417445808822322168817979655788285842879370622277181298844768626248252195611482499341236955)
def q11EdgeS002G022082P02LogH1 : Rat := ((15652142583274981682351465036372067445134315458784928960751309273460007574472384440125367782358919961 : Rat) / 46881058809398698403046873203390911215716241909868502709523637516444985865040720483857479458890818795)
def q11EdgeS002G022082P02LogH2 : Rat := ((2148787452031994622371055055470667313910395253142820723421749037487795280416 : Rat) / 10723410401996524599622900635186443369490973629789257071038869347373131112955)
def q11EdgeS002G022082P02LogH3 : Rat := ((70227106819028802382507727209472632271713178022365 : Rat) / 490567122714360722376331653928123373172116594468559)
def q11EdgeS002G022082P02LogH4 : Rat := ((1785018155986620373543484 : Rat) / 16030088301242059011091113)
def q11EdgeS002G022082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082P02LogP1 : Rat := ((11691700879174783600081 : Rat) / 4371842263975107003024849)
def q11EdgeS002G022082P02LogP2 : Rat := ((136695869448096407782434173649255274943206561 : Rat) / 19113004781078989183493441062134676876835711472801)
def q11EdgeS002G022082P02LogP3 : Rat := ((1598207217005870211924968737539214206412693966661420234545599331441 : Rat) / 83559042093479412464594030923530727554475119193163042111991189719790632049)
def q11EdgeS002G022082P02LogP4 : Rat := ((18685760724171016915986795272085235487085062954681953739535961089996851290944044713446721 : Rat) / 365306951761548299244521089896552554927659027869105215918366006621649240506810808965123216562785601)
def q11EdgeS002G022082P02LogP5 : Rat := ((218468325086839919552589447405926913907587391077344720585869772156984780207234758821605923523511412926364784401 : Rat) / 1597064371035052519869314717164965595460616692121990925854386928220409165293797056705308822167028256479887238531032462399249)
def q11EdgeS002G022082P02LogP6 : Rat := ((2554266308489648719127643457057145975566475137617846298213443777489606031014781448448467984640203220237025201253578184856866171136481 : Rat) / 6982113515579864313267072840502903578760439866456723658621157303034337972479909749631991655019085679628795746398776416229205062556586507498905938401)
theorem q11EdgeS002G022082P02LogH6_exact : hsum (q11EdgeS002G022082P02LogY ^ 2) 6 0 = q11EdgeS002G022082P02LogH6 := by
  have hBridge1 : q11EdgeS002G022082P02LogY = N3.frac (-108128168759) (2090895086793) := rfl
  have hInt2 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108128168759 : Int) * (-108128168759 : Int) * (4371842263975107003024849 : Int) = (11691700879174783600081 : Int) * 2090895086793 * 2090895086793 := rfl
  have hBridge6 : (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) = N3.frac (11691700879174783600081) (4371842263975107003024849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P02LogY ^ 2) = (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) := pow_two q11EdgeS002G022082P02LogY
  have hBridge8 : (q11EdgeS002G022082P02LogY ^ 2) = N3.frac (11691700879174783600081) (4371842263975107003024849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G022082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G022082P02LogH5_exact : hsum (q11EdgeS002G022082P02LogY ^ 2) 5 1 = q11EdgeS002G022082P02LogH5 := by
  have hBridge1 : q11EdgeS002G022082P02LogY = N3.frac (-108128168759) (2090895086793) := rfl
  have hInt2 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108128168759 : Int) * (-108128168759 : Int) * (4371842263975107003024849 : Int) = (11691700879174783600081 : Int) * 2090895086793 * 2090895086793 := rfl
  have hBridge6 : (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) = N3.frac (11691700879174783600081) (4371842263975107003024849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P02LogY ^ 2) = (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) := pow_two q11EdgeS002G022082P02LogY
  have hBridge8 : (q11EdgeS002G022082P02LogY ^ 2) = N3.frac (11691700879174783600081) (4371842263975107003024849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11691700879174783600081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4371842263975107003024849 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G022082P02LogY ^ 2) * q11EdgeS002G022082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082P02LogY ^ 2) * q11EdgeS002G022082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082P02LogY ^ 2) * q11EdgeS002G022082P02LogH6)) = q11EdgeS002G022082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P02LogY ^ 2) 5 0 q11EdgeS002G022082P02LogH6 q11EdgeS002G022082P02LogH5 q11EdgeS002G022082P02LogH6_exact hBridge32
theorem q11EdgeS002G022082P02LogH4_exact : hsum (q11EdgeS002G022082P02LogY ^ 2) 4 2 = q11EdgeS002G022082P02LogH4 := by
  have hBridge1 : q11EdgeS002G022082P02LogY = N3.frac (-108128168759) (2090895086793) := rfl
  have hInt2 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108128168759 : Int) * (-108128168759 : Int) * (4371842263975107003024849 : Int) = (11691700879174783600081 : Int) * 2090895086793 * 2090895086793 := rfl
  have hBridge6 : (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) = N3.frac (11691700879174783600081) (4371842263975107003024849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P02LogY ^ 2) = (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) := pow_two q11EdgeS002G022082P02LogY
  have hBridge8 : (q11EdgeS002G022082P02LogY ^ 2) = N3.frac (11691700879174783600081) (4371842263975107003024849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P02LogH4 = N3.frac (1785018155986620373543484) (16030088301242059011091113) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48090264903726177033273339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11691700879174783600081 : Int) * (1 : Int) * (48090264903726177033273339 : Int) = (11691700879174783600081 : Int) * 4371842263975107003024849 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G022082P02LogY ^ 2) * q11EdgeS002G022082P02LogH5) = N3.frac (11691700879174783600081) (48090264903726177033273339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48090264903726177033273339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16030088301242059011091113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48090264903726177033273339 + (11691700879174783600081 : Int) * 9) * (16030088301242059011091113 : Int) = (1785018155986620373543484 : Int) * 9 * 48090264903726177033273339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082P02LogY ^ 2) * q11EdgeS002G022082P02LogH5)) = N3.frac (1785018155986620373543484) (16030088301242059011091113) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16030088301242059011091113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16030088301242059011091113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1785018155986620373543484 : Int) * 16030088301242059011091113 = (1785018155986620373543484 : Int) * 16030088301242059011091113 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082P02LogY ^ 2) * q11EdgeS002G022082P02LogH5)) = q11EdgeS002G022082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P02LogY ^ 2) 4 1 q11EdgeS002G022082P02LogH5 q11EdgeS002G022082P02LogH4 q11EdgeS002G022082P02LogH5_exact hBridge32
theorem q11EdgeS002G022082P02LogH3_exact : hsum (q11EdgeS002G022082P02LogY ^ 2) 3 3 = q11EdgeS002G022082P02LogH3 := by
  have hBridge1 : q11EdgeS002G022082P02LogY = N3.frac (-108128168759) (2090895086793) := rfl
  have hInt2 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108128168759 : Int) * (-108128168759 : Int) * (4371842263975107003024849 : Int) = (11691700879174783600081 : Int) * 2090895086793 * 2090895086793 := rfl
  have hBridge6 : (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) = N3.frac (11691700879174783600081) (4371842263975107003024849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P02LogY ^ 2) = (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) := pow_two q11EdgeS002G022082P02LogY
  have hBridge8 : (q11EdgeS002G022082P02LogY ^ 2) = N3.frac (11691700879174783600081) (4371842263975107003024849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P02LogH3 = N3.frac (70227106819028802382507727209472632271713178022365) (490567122714360722376331653928123373172116594468559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P02LogH4 = N3.frac (1785018155986620373543484) (16030088301242059011091113) := rfl
  have hInt19 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16030088301242059011091113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70081017530622960339475950561160481881730942066937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11691700879174783600081 : Int) * (1785018155986620373543484 : Int) * (70081017530622960339475950561160481881730942066937 : Int) = (20869898343691720433110949758878627140319422204 : Int) * 4371842263975107003024849 * 16030088301242059011091113 := rfl
  have hBridge23 : ((q11EdgeS002G022082P02LogY ^ 2) * q11EdgeS002G022082P02LogH4) = N3.frac (20869898343691720433110949758878627140319422204) (70081017530622960339475950561160481881730942066937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70081017530622960339475950561160481881730942066937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (490567122714360722376331653928123373172116594468559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70081017530622960339475950561160481881730942066937 + (20869898343691720433110949758878627140319422204 : Int) * 7) * (490567122714360722376331653928123373172116594468559 : Int) = (70227106819028802382507727209472632271713178022365 : Int) * 7 * 70081017530622960339475950561160481881730942066937 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082P02LogY ^ 2) * q11EdgeS002G022082P02LogH4)) = N3.frac (70227106819028802382507727209472632271713178022365) (490567122714360722376331653928123373172116594468559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (490567122714360722376331653928123373172116594468559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (490567122714360722376331653928123373172116594468559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70227106819028802382507727209472632271713178022365 : Int) * 490567122714360722376331653928123373172116594468559 = (70227106819028802382507727209472632271713178022365 : Int) * 490567122714360722376331653928123373172116594468559 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082P02LogY ^ 2) * q11EdgeS002G022082P02LogH4)) = q11EdgeS002G022082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P02LogY ^ 2) 3 2 q11EdgeS002G022082P02LogH4 q11EdgeS002G022082P02LogH3 q11EdgeS002G022082P02LogH4_exact hBridge32
theorem q11EdgeS002G022082P02LogH2_exact : hsum (q11EdgeS002G022082P02LogY ^ 2) 2 4 = q11EdgeS002G022082P02LogH2 := by
  have hBridge1 : q11EdgeS002G022082P02LogY = N3.frac (-108128168759) (2090895086793) := rfl
  have hInt2 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108128168759 : Int) * (-108128168759 : Int) * (4371842263975107003024849 : Int) = (11691700879174783600081 : Int) * 2090895086793 * 2090895086793 := rfl
  have hBridge6 : (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) = N3.frac (11691700879174783600081) (4371842263975107003024849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P02LogY ^ 2) = (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) := pow_two q11EdgeS002G022082P02LogY
  have hBridge8 : (q11EdgeS002G022082P02LogY ^ 2) = N3.frac (11691700879174783600081) (4371842263975107003024849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P02LogH2 = N3.frac (2148787452031994622371055055470667313910395253142820723421749037487795280416) (10723410401996524599622900635186443369490973629789257071038869347373131112955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P02LogH3 = N3.frac (70227106819028802382507727209472632271713178022365) (490567122714360722376331653928123373172116594468559) := rfl
  have hInt19 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (490567122714360722376331653928123373172116594468559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2144682080399304919924580127037288673898194725957851414207773869474626222591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11691700879174783600081 : Int) * (70227106819028802382507727209472632271713178022365 : Int) * (2144682080399304919924580127037288673898194725957851414207773869474626222591 : Int) = (821074326537940489294985686675728002440105436993861842795033602633811565 : Int) * 4371842263975107003024849 * 490567122714360722376331653928123373172116594468559 := rfl
  have hBridge23 : ((q11EdgeS002G022082P02LogY ^ 2) * q11EdgeS002G022082P02LogH3) = N3.frac (821074326537940489294985686675728002440105436993861842795033602633811565) (2144682080399304919924580127037288673898194725957851414207773869474626222591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2144682080399304919924580127037288673898194725957851414207773869474626222591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10723410401996524599622900635186443369490973629789257071038869347373131112955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2144682080399304919924580127037288673898194725957851414207773869474626222591 + (821074326537940489294985686675728002440105436993861842795033602633811565 : Int) * 5) * (10723410401996524599622900635186443369490973629789257071038869347373131112955 : Int) = (2148787452031994622371055055470667313910395253142820723421749037487795280416 : Int) * 5 * 2144682080399304919924580127037288673898194725957851414207773869474626222591 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082P02LogY ^ 2) * q11EdgeS002G022082P02LogH3)) = N3.frac (2148787452031994622371055055470667313910395253142820723421749037487795280416) (10723410401996524599622900635186443369490973629789257071038869347373131112955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10723410401996524599622900635186443369490973629789257071038869347373131112955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10723410401996524599622900635186443369490973629789257071038869347373131112955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2148787452031994622371055055470667313910395253142820723421749037487795280416 : Int) * 10723410401996524599622900635186443369490973629789257071038869347373131112955 = (2148787452031994622371055055470667313910395253142820723421749037487795280416 : Int) * 10723410401996524599622900635186443369490973629789257071038869347373131112955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082P02LogY ^ 2) * q11EdgeS002G022082P02LogH3)) = q11EdgeS002G022082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P02LogY ^ 2) 2 3 q11EdgeS002G022082P02LogH3 q11EdgeS002G022082P02LogH2 q11EdgeS002G022082P02LogH3_exact hBridge32
theorem q11EdgeS002G022082P02LogH1_exact : hsum (q11EdgeS002G022082P02LogY ^ 2) 1 5 = q11EdgeS002G022082P02LogH1 := by
  have hBridge1 : q11EdgeS002G022082P02LogY = N3.frac (-108128168759) (2090895086793) := rfl
  have hInt2 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108128168759 : Int) * (-108128168759 : Int) * (4371842263975107003024849 : Int) = (11691700879174783600081 : Int) * 2090895086793 * 2090895086793 := rfl
  have hBridge6 : (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) = N3.frac (11691700879174783600081) (4371842263975107003024849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P02LogY ^ 2) = (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) := pow_two q11EdgeS002G022082P02LogY
  have hBridge8 : (q11EdgeS002G022082P02LogY ^ 2) = N3.frac (11691700879174783600081) (4371842263975107003024849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P02LogH1 = N3.frac (15652142583274981682351465036372067445134315458784928960751309273460007574472384440125367782358919961) (46881058809398698403046873203390911215716241909868502709523637516444985865040720483857479458890818795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P02LogH2 = N3.frac (2148787452031994622371055055470667313910395253142820723421749037487795280416) (10723410401996524599622900635186443369490973629789257071038869347373131112955) := rfl
  have hInt19 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10723410401996524599622900635186443369490973629789257071038869347373131112955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46881058809398698403046873203390911215716241909868502709523637516444985865040720483857479458890818795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11691700879174783600081 : Int) * (2148787452031994622371055055470667313910395253142820723421749037487795280416 : Int) * (46881058809398698403046873203390911215716241909868502709523637516444985865040720483857479458890818795 : Int) = (25122980142082214669173968575097039895568155495428057576763434645012286125477612172874629395313696 : Int) * 4371842263975107003024849 * 10723410401996524599622900635186443369490973629789257071038869347373131112955 := rfl
  have hBridge23 : ((q11EdgeS002G022082P02LogY ^ 2) * q11EdgeS002G022082P02LogH2) = N3.frac (25122980142082214669173968575097039895568155495428057576763434645012286125477612172874629395313696) (46881058809398698403046873203390911215716241909868502709523637516444985865040720483857479458890818795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46881058809398698403046873203390911215716241909868502709523637516444985865040720483857479458890818795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46881058809398698403046873203390911215716241909868502709523637516444985865040720483857479458890818795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46881058809398698403046873203390911215716241909868502709523637516444985865040720483857479458890818795 + (25122980142082214669173968575097039895568155495428057576763434645012286125477612172874629395313696 : Int) * 3) * (46881058809398698403046873203390911215716241909868502709523637516444985865040720483857479458890818795 : Int) = (15652142583274981682351465036372067445134315458784928960751309273460007574472384440125367782358919961 : Int) * 3 * 46881058809398698403046873203390911215716241909868502709523637516444985865040720483857479458890818795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082P02LogY ^ 2) * q11EdgeS002G022082P02LogH2)) = N3.frac (15652142583274981682351465036372067445134315458784928960751309273460007574472384440125367782358919961) (46881058809398698403046873203390911215716241909868502709523637516444985865040720483857479458890818795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46881058809398698403046873203390911215716241909868502709523637516444985865040720483857479458890818795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46881058809398698403046873203390911215716241909868502709523637516444985865040720483857479458890818795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15652142583274981682351465036372067445134315458784928960751309273460007574472384440125367782358919961 : Int) * 46881058809398698403046873203390911215716241909868502709523637516444985865040720483857479458890818795 = (15652142583274981682351465036372067445134315458784928960751309273460007574472384440125367782358919961 : Int) * 46881058809398698403046873203390911215716241909868502709523637516444985865040720483857479458890818795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082P02LogY ^ 2) * q11EdgeS002G022082P02LogH2)) = q11EdgeS002G022082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P02LogY ^ 2) 1 4 q11EdgeS002G022082P02LogH2 q11EdgeS002G022082P02LogH1 q11EdgeS002G022082P02LogH2_exact hBridge32
theorem q11EdgeS002G022082P02LogH0_exact : hsum (q11EdgeS002G022082P02LogY ^ 2) 0 6 = q11EdgeS002G022082P02LogH0 := by
  have hBridge1 : q11EdgeS002G022082P02LogY = N3.frac (-108128168759) (2090895086793) := rfl
  have hInt2 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108128168759 : Int) * (-108128168759 : Int) * (4371842263975107003024849 : Int) = (11691700879174783600081 : Int) * 2090895086793 * 2090895086793 := rfl
  have hBridge6 : (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) = N3.frac (11691700879174783600081) (4371842263975107003024849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P02LogY ^ 2) = (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) := pow_two q11EdgeS002G022082P02LogY
  have hBridge8 : (q11EdgeS002G022082P02LogY ^ 2) = N3.frac (11691700879174783600081) (4371842263975107003024849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P02LogH0 = N3.frac (205139594452033585221759332150027561204405734692200157375784502388480422053085777292932182342206391672825684820514765853353796) (204956594282831740049895388702837251417445808822322168817979655788285842879370622277181298844768626248252195611482499341236955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P02LogH1 = N3.frac (15652142583274981682351465036372067445134315458784928960751309273460007574472384440125367782358919961) (46881058809398698403046873203390911215716241909868502709523637516444985865040720483857479458890818795) := rfl
  have hInt19 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46881058809398698403046873203390911215716241909868502709523637516444985865040720483857479458890818795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (204956594282831740049895388702837251417445808822322168817979655788285842879370622277181298844768626248252195611482499341236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11691700879174783600081 : Int) * (15652142583274981682351465036372067445134315458784928960751309273460007574472384440125367782358919961 : Int) * (204956594282831740049895388702837251417445808822322168817979655788285842879370622277181298844768626248252195611482499341236955 : Int) = (183000169201845171863943447190309786959925869877988557804846600194579173715155015750883497437765424573489209032266512116841 : Int) * 4371842263975107003024849 * 46881058809398698403046873203390911215716241909868502709523637516444985865040720483857479458890818795 := rfl
  have hBridge23 : ((q11EdgeS002G022082P02LogY ^ 2) * q11EdgeS002G022082P02LogH1) = N3.frac (183000169201845171863943447190309786959925869877988557804846600194579173715155015750883497437765424573489209032266512116841) (204956594282831740049895388702837251417445808822322168817979655788285842879370622277181298844768626248252195611482499341236955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (204956594282831740049895388702837251417445808822322168817979655788285842879370622277181298844768626248252195611482499341236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (204956594282831740049895388702837251417445808822322168817979655788285842879370622277181298844768626248252195611482499341236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 204956594282831740049895388702837251417445808822322168817979655788285842879370622277181298844768626248252195611482499341236955 + (183000169201845171863943447190309786959925869877988557804846600194579173715155015750883497437765424573489209032266512116841 : Int) * 1) * (204956594282831740049895388702837251417445808822322168817979655788285842879370622277181298844768626248252195611482499341236955 : Int) = (205139594452033585221759332150027561204405734692200157375784502388480422053085777292932182342206391672825684820514765853353796 : Int) * 1 * 204956594282831740049895388702837251417445808822322168817979655788285842879370622277181298844768626248252195611482499341236955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082P02LogY ^ 2) * q11EdgeS002G022082P02LogH1)) = N3.frac (205139594452033585221759332150027561204405734692200157375784502388480422053085777292932182342206391672825684820514765853353796) (204956594282831740049895388702837251417445808822322168817979655788285842879370622277181298844768626248252195611482499341236955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (204956594282831740049895388702837251417445808822322168817979655788285842879370622277181298844768626248252195611482499341236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (204956594282831740049895388702837251417445808822322168817979655788285842879370622277181298844768626248252195611482499341236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (205139594452033585221759332150027561204405734692200157375784502388480422053085777292932182342206391672825684820514765853353796 : Int) * 204956594282831740049895388702837251417445808822322168817979655788285842879370622277181298844768626248252195611482499341236955 = (205139594452033585221759332150027561204405734692200157375784502388480422053085777292932182342206391672825684820514765853353796 : Int) * 204956594282831740049895388702837251417445808822322168817979655788285842879370622277181298844768626248252195611482499341236955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082P02LogY ^ 2) * q11EdgeS002G022082P02LogH1)) = q11EdgeS002G022082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P02LogY ^ 2) 0 5 q11EdgeS002G022082P02LogH1 q11EdgeS002G022082P02LogH0 q11EdgeS002G022082P02LogH1_exact hBridge32
theorem q11EdgeS002G022082P02LogP0_exact : (q11EdgeS002G022082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G022082P02LogP0 := by
  have hBridge1 : q11EdgeS002G022082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G022082P02LogP1_exact : (q11EdgeS002G022082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G022082P02LogP1 := by
  have hBridge1 : q11EdgeS002G022082P02LogP1 = N3.frac (11691700879174783600081) (4371842263975107003024849) := rfl
  have hBridge2 : q11EdgeS002G022082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082P02LogY = N3.frac (-108128168759) (2090895086793) := rfl
  have hInt4 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108128168759 : Int) * (-108128168759 : Int) * (4371842263975107003024849 : Int) = (11691700879174783600081 : Int) * 2090895086793 * 2090895086793 := rfl
  have hBridge8 : (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) = N3.frac (11691700879174783600081) (4371842263975107003024849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P02LogY ^ 2) = (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) := pow_two q11EdgeS002G022082P02LogY
  have hBridge10 : (q11EdgeS002G022082P02LogY ^ 2) = N3.frac (11691700879174783600081) (4371842263975107003024849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11691700879174783600081 : Int) * (4371842263975107003024849 : Int) = (11691700879174783600081 : Int) * 1 * 4371842263975107003024849 := rfl
  have hBridge15 : (q11EdgeS002G022082P02LogP0 * (q11EdgeS002G022082P02LogY ^ 2)) = N3.frac (11691700879174783600081) (4371842263975107003024849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11691700879174783600081 : Int) * 4371842263975107003024849 = (11691700879174783600081 : Int) * 4371842263975107003024849 := rfl
  have hBridge19 : (q11EdgeS002G022082P02LogP0 * (q11EdgeS002G022082P02LogY ^ 2)) = q11EdgeS002G022082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P02LogY ^ 2) 0 q11EdgeS002G022082P02LogP0 q11EdgeS002G022082P02LogP1 q11EdgeS002G022082P02LogP0_exact hBridge19
theorem q11EdgeS002G022082P02LogP2_exact : (q11EdgeS002G022082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G022082P02LogP2 := by
  have hBridge1 : q11EdgeS002G022082P02LogP2 = N3.frac (136695869448096407782434173649255274943206561) (19113004781078989183493441062134676876835711472801) := rfl
  have hBridge2 : q11EdgeS002G022082P02LogP1 = N3.frac (11691700879174783600081) (4371842263975107003024849) := rfl
  have hBridge3 : q11EdgeS002G022082P02LogY = N3.frac (-108128168759) (2090895086793) := rfl
  have hInt4 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108128168759 : Int) * (-108128168759 : Int) * (4371842263975107003024849 : Int) = (11691700879174783600081 : Int) * 2090895086793 * 2090895086793 := rfl
  have hBridge8 : (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) = N3.frac (11691700879174783600081) (4371842263975107003024849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P02LogY ^ 2) = (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) := pow_two q11EdgeS002G022082P02LogY
  have hBridge10 : (q11EdgeS002G022082P02LogY ^ 2) = N3.frac (11691700879174783600081) (4371842263975107003024849) := hBridge9.trans hBridge8
  have hInt11 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19113004781078989183493441062134676876835711472801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11691700879174783600081 : Int) * (11691700879174783600081 : Int) * (19113004781078989183493441062134676876835711472801 : Int) = (136695869448096407782434173649255274943206561 : Int) * 4371842263975107003024849 * 4371842263975107003024849 := rfl
  have hBridge15 : (q11EdgeS002G022082P02LogP1 * (q11EdgeS002G022082P02LogY ^ 2)) = N3.frac (136695869448096407782434173649255274943206561) (19113004781078989183493441062134676876835711472801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19113004781078989183493441062134676876835711472801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19113004781078989183493441062134676876835711472801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (136695869448096407782434173649255274943206561 : Int) * 19113004781078989183493441062134676876835711472801 = (136695869448096407782434173649255274943206561 : Int) * 19113004781078989183493441062134676876835711472801 := rfl
  have hBridge19 : (q11EdgeS002G022082P02LogP1 * (q11EdgeS002G022082P02LogY ^ 2)) = q11EdgeS002G022082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P02LogY ^ 2) 1 q11EdgeS002G022082P02LogP1 q11EdgeS002G022082P02LogP2 q11EdgeS002G022082P02LogP1_exact hBridge19
theorem q11EdgeS002G022082P02LogP3_exact : (q11EdgeS002G022082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G022082P02LogP3 := by
  have hBridge1 : q11EdgeS002G022082P02LogP3 = N3.frac (1598207217005870211924968737539214206412693966661420234545599331441) (83559042093479412464594030923530727554475119193163042111991189719790632049) := rfl
  have hBridge2 : q11EdgeS002G022082P02LogP2 = N3.frac (136695869448096407782434173649255274943206561) (19113004781078989183493441062134676876835711472801) := rfl
  have hBridge3 : q11EdgeS002G022082P02LogY = N3.frac (-108128168759) (2090895086793) := rfl
  have hInt4 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108128168759 : Int) * (-108128168759 : Int) * (4371842263975107003024849 : Int) = (11691700879174783600081 : Int) * 2090895086793 * 2090895086793 := rfl
  have hBridge8 : (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) = N3.frac (11691700879174783600081) (4371842263975107003024849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P02LogY ^ 2) = (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) := pow_two q11EdgeS002G022082P02LogY
  have hBridge10 : (q11EdgeS002G022082P02LogY ^ 2) = N3.frac (11691700879174783600081) (4371842263975107003024849) := hBridge9.trans hBridge8
  have hInt11 : (19113004781078989183493441062134676876835711472801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83559042093479412464594030923530727554475119193163042111991189719790632049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (136695869448096407782434173649255274943206561 : Int) * (11691700879174783600081 : Int) * (83559042093479412464594030923530727554475119193163042111991189719790632049 : Int) = (1598207217005870211924968737539214206412693966661420234545599331441 : Int) * 19113004781078989183493441062134676876835711472801 * 4371842263975107003024849 := rfl
  have hBridge15 : (q11EdgeS002G022082P02LogP2 * (q11EdgeS002G022082P02LogY ^ 2)) = N3.frac (1598207217005870211924968737539214206412693966661420234545599331441) (83559042093479412464594030923530727554475119193163042111991189719790632049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83559042093479412464594030923530727554475119193163042111991189719790632049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (83559042093479412464594030923530727554475119193163042111991189719790632049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1598207217005870211924968737539214206412693966661420234545599331441 : Int) * 83559042093479412464594030923530727554475119193163042111991189719790632049 = (1598207217005870211924968737539214206412693966661420234545599331441 : Int) * 83559042093479412464594030923530727554475119193163042111991189719790632049 := rfl
  have hBridge19 : (q11EdgeS002G022082P02LogP2 * (q11EdgeS002G022082P02LogY ^ 2)) = q11EdgeS002G022082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P02LogY ^ 2) 2 q11EdgeS002G022082P02LogP2 q11EdgeS002G022082P02LogP3 q11EdgeS002G022082P02LogP2_exact hBridge19
theorem q11EdgeS002G022082P02LogP4_exact : (q11EdgeS002G022082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G022082P02LogP4 := by
  have hBridge1 : q11EdgeS002G022082P02LogP4 = N3.frac (18685760724171016915986795272085235487085062954681953739535961089996851290944044713446721) (365306951761548299244521089896552554927659027869105215918366006621649240506810808965123216562785601) := rfl
  have hBridge2 : q11EdgeS002G022082P02LogP3 = N3.frac (1598207217005870211924968737539214206412693966661420234545599331441) (83559042093479412464594030923530727554475119193163042111991189719790632049) := rfl
  have hBridge3 : q11EdgeS002G022082P02LogY = N3.frac (-108128168759) (2090895086793) := rfl
  have hInt4 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108128168759 : Int) * (-108128168759 : Int) * (4371842263975107003024849 : Int) = (11691700879174783600081 : Int) * 2090895086793 * 2090895086793 := rfl
  have hBridge8 : (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) = N3.frac (11691700879174783600081) (4371842263975107003024849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P02LogY ^ 2) = (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) := pow_two q11EdgeS002G022082P02LogY
  have hBridge10 : (q11EdgeS002G022082P02LogY ^ 2) = N3.frac (11691700879174783600081) (4371842263975107003024849) := hBridge9.trans hBridge8
  have hInt11 : (83559042093479412464594030923530727554475119193163042111991189719790632049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (365306951761548299244521089896552554927659027869105215918366006621649240506810808965123216562785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1598207217005870211924968737539214206412693966661420234545599331441 : Int) * (11691700879174783600081 : Int) * (365306951761548299244521089896552554927659027869105215918366006621649240506810808965123216562785601 : Int) = (18685760724171016915986795272085235487085062954681953739535961089996851290944044713446721 : Int) * 83559042093479412464594030923530727554475119193163042111991189719790632049 * 4371842263975107003024849 := rfl
  have hBridge15 : (q11EdgeS002G022082P02LogP3 * (q11EdgeS002G022082P02LogY ^ 2)) = N3.frac (18685760724171016915986795272085235487085062954681953739535961089996851290944044713446721) (365306951761548299244521089896552554927659027869105215918366006621649240506810808965123216562785601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (365306951761548299244521089896552554927659027869105215918366006621649240506810808965123216562785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (365306951761548299244521089896552554927659027869105215918366006621649240506810808965123216562785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18685760724171016915986795272085235487085062954681953739535961089996851290944044713446721 : Int) * 365306951761548299244521089896552554927659027869105215918366006621649240506810808965123216562785601 = (18685760724171016915986795272085235487085062954681953739535961089996851290944044713446721 : Int) * 365306951761548299244521089896552554927659027869105215918366006621649240506810808965123216562785601 := rfl
  have hBridge19 : (q11EdgeS002G022082P02LogP3 * (q11EdgeS002G022082P02LogY ^ 2)) = q11EdgeS002G022082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P02LogY ^ 2) 3 q11EdgeS002G022082P02LogP3 q11EdgeS002G022082P02LogP4 q11EdgeS002G022082P02LogP3_exact hBridge19
theorem q11EdgeS002G022082P02LogP5_exact : (q11EdgeS002G022082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G022082P02LogP5 := by
  have hBridge1 : q11EdgeS002G022082P02LogP5 = N3.frac (218468325086839919552589447405926913907587391077344720585869772156984780207234758821605923523511412926364784401) (1597064371035052519869314717164965595460616692121990925854386928220409165293797056705308822167028256479887238531032462399249) := rfl
  have hBridge2 : q11EdgeS002G022082P02LogP4 = N3.frac (18685760724171016915986795272085235487085062954681953739535961089996851290944044713446721) (365306951761548299244521089896552554927659027869105215918366006621649240506810808965123216562785601) := rfl
  have hBridge3 : q11EdgeS002G022082P02LogY = N3.frac (-108128168759) (2090895086793) := rfl
  have hInt4 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108128168759 : Int) * (-108128168759 : Int) * (4371842263975107003024849 : Int) = (11691700879174783600081 : Int) * 2090895086793 * 2090895086793 := rfl
  have hBridge8 : (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) = N3.frac (11691700879174783600081) (4371842263975107003024849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P02LogY ^ 2) = (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) := pow_two q11EdgeS002G022082P02LogY
  have hBridge10 : (q11EdgeS002G022082P02LogY ^ 2) = N3.frac (11691700879174783600081) (4371842263975107003024849) := hBridge9.trans hBridge8
  have hInt11 : (365306951761548299244521089896552554927659027869105215918366006621649240506810808965123216562785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1597064371035052519869314717164965595460616692121990925854386928220409165293797056705308822167028256479887238531032462399249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18685760724171016915986795272085235487085062954681953739535961089996851290944044713446721 : Int) * (11691700879174783600081 : Int) * (1597064371035052519869314717164965595460616692121990925854386928220409165293797056705308822167028256479887238531032462399249 : Int) = (218468325086839919552589447405926913907587391077344720585869772156984780207234758821605923523511412926364784401 : Int) * 365306951761548299244521089896552554927659027869105215918366006621649240506810808965123216562785601 * 4371842263975107003024849 := rfl
  have hBridge15 : (q11EdgeS002G022082P02LogP4 * (q11EdgeS002G022082P02LogY ^ 2)) = N3.frac (218468325086839919552589447405926913907587391077344720585869772156984780207234758821605923523511412926364784401) (1597064371035052519869314717164965595460616692121990925854386928220409165293797056705308822167028256479887238531032462399249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1597064371035052519869314717164965595460616692121990925854386928220409165293797056705308822167028256479887238531032462399249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1597064371035052519869314717164965595460616692121990925854386928220409165293797056705308822167028256479887238531032462399249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (218468325086839919552589447405926913907587391077344720585869772156984780207234758821605923523511412926364784401 : Int) * 1597064371035052519869314717164965595460616692121990925854386928220409165293797056705308822167028256479887238531032462399249 = (218468325086839919552589447405926913907587391077344720585869772156984780207234758821605923523511412926364784401 : Int) * 1597064371035052519869314717164965595460616692121990925854386928220409165293797056705308822167028256479887238531032462399249 := rfl
  have hBridge19 : (q11EdgeS002G022082P02LogP4 * (q11EdgeS002G022082P02LogY ^ 2)) = q11EdgeS002G022082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P02LogY ^ 2) 4 q11EdgeS002G022082P02LogP4 q11EdgeS002G022082P02LogP5 q11EdgeS002G022082P02LogP4_exact hBridge19
theorem q11EdgeS002G022082P02LogP6_exact : (q11EdgeS002G022082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G022082P02LogP6 := by
  have hBridge1 : q11EdgeS002G022082P02LogP6 = N3.frac (2554266308489648719127643457057145975566475137617846298213443777489606031014781448448467984640203220237025201253578184856866171136481) (6982113515579864313267072840502903578760439866456723658621157303034337972479909749631991655019085679628795746398776416229205062556586507498905938401) := rfl
  have hBridge2 : q11EdgeS002G022082P02LogP5 = N3.frac (218468325086839919552589447405926913907587391077344720585869772156984780207234758821605923523511412926364784401) (1597064371035052519869314717164965595460616692121990925854386928220409165293797056705308822167028256479887238531032462399249) := rfl
  have hBridge3 : q11EdgeS002G022082P02LogY = N3.frac (-108128168759) (2090895086793) := rfl
  have hInt4 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108128168759 : Int) * (-108128168759 : Int) * (4371842263975107003024849 : Int) = (11691700879174783600081 : Int) * 2090895086793 * 2090895086793 := rfl
  have hBridge8 : (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) = N3.frac (11691700879174783600081) (4371842263975107003024849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P02LogY ^ 2) = (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) := pow_two q11EdgeS002G022082P02LogY
  have hBridge10 : (q11EdgeS002G022082P02LogY ^ 2) = N3.frac (11691700879174783600081) (4371842263975107003024849) := hBridge9.trans hBridge8
  have hInt11 : (1597064371035052519869314717164965595460616692121990925854386928220409165293797056705308822167028256479887238531032462399249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6982113515579864313267072840502903578760439866456723658621157303034337972479909749631991655019085679628795746398776416229205062556586507498905938401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (218468325086839919552589447405926913907587391077344720585869772156984780207234758821605923523511412926364784401 : Int) * (11691700879174783600081 : Int) * (6982113515579864313267072840502903578760439866456723658621157303034337972479909749631991655019085679628795746398776416229205062556586507498905938401 : Int) = (2554266308489648719127643457057145975566475137617846298213443777489606031014781448448467984640203220237025201253578184856866171136481 : Int) * 1597064371035052519869314717164965595460616692121990925854386928220409165293797056705308822167028256479887238531032462399249 * 4371842263975107003024849 := rfl
  have hBridge15 : (q11EdgeS002G022082P02LogP5 * (q11EdgeS002G022082P02LogY ^ 2)) = N3.frac (2554266308489648719127643457057145975566475137617846298213443777489606031014781448448467984640203220237025201253578184856866171136481) (6982113515579864313267072840502903578760439866456723658621157303034337972479909749631991655019085679628795746398776416229205062556586507498905938401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6982113515579864313267072840502903578760439866456723658621157303034337972479909749631991655019085679628795746398776416229205062556586507498905938401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6982113515579864313267072840502903578760439866456723658621157303034337972479909749631991655019085679628795746398776416229205062556586507498905938401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2554266308489648719127643457057145975566475137617846298213443777489606031014781448448467984640203220237025201253578184856866171136481 : Int) * 6982113515579864313267072840502903578760439866456723658621157303034337972479909749631991655019085679628795746398776416229205062556586507498905938401 = (2554266308489648719127643457057145975566475137617846298213443777489606031014781448448467984640203220237025201253578184856866171136481 : Int) * 6982113515579864313267072840502903578760439866456723658621157303034337972479909749631991655019085679628795746398776416229205062556586507498905938401 := rfl
  have hBridge19 : (q11EdgeS002G022082P02LogP5 * (q11EdgeS002G022082P02LogY ^ 2)) = q11EdgeS002G022082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P02LogY ^ 2) 5 q11EdgeS002G022082P02LogP5 q11EdgeS002G022082P02LogP6 q11EdgeS002G022082P02LogP5_exact hBridge19
def q11EdgeS002G022082P02LogPositive : QI := ⟨((1410425342935 : Rat) / 1099511627776), ((1410425342937 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G022082P02LogPositive_exact : logPos q11EdgeS002G022082P02LogArgument q11EdgeS002G022082P02LogK = q11EdgeS002G022082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G022082P02LogArgument q11EdgeS002G022082P02LogK q11EdgeS002G022082P02LogDown q11EdgeS002G022082P02LogUp q11EdgeS002G022082P02LogY q11EdgeS002G022082P02LogH0 q11EdgeS002G022082P02LogP6 q11EdgeS002G022082P02LogPositive
    q11EdgeS002G022082P02LogDown_exact q11EdgeS002G022082P02LogUp_exact q11EdgeS002G022082P02LogY_exact q11EdgeS002G022082P02LogH0_exact q11EdgeS002G022082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P02LogDown = N3.frac (991383459017) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G022082P02LogUp = N3.frac (495691729509) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G022082P02LogY = N3.frac (-108128168759) (2090895086793) := rfl
  have hBridge7 : q11EdgeS002G022082P02LogH0 = N3.frac (205139594452033585221759332150027561204405734692200157375784502388480422053085777292932182342206391672825684820514765853353796) (204956594282831740049895388702837251417445808822322168817979655788285842879370622277181298844768626248252195611482499341236955) := rfl
  have hBridge8 : q11EdgeS002G022082P02LogP6 = N3.frac (2554266308489648719127643457057145975566475137617846298213443777489606031014781448448467984640203220237025201253578184856866171136481) (6982113515579864313267072840502903578760439866456723658621157303034337972479909749631991655019085679628795746398776416229205062556586507498905938401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (991383459017 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 991383459016 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G022082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2090895086793 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2090895086792 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-108128168759 : Int) * 1 < (0 : Int) * 2090895086793 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108128168758 rfl
  have hBridge16 : q11EdgeS002G022082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G022082P02LogY) = N3.frac (108128168759) (2090895086793) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-108128168759) (2090895086793))
  have hInt18 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (204956594282831740049895388702837251417445808822322168817979655788285842879370622277181298844768626248252195611482499341236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (428542735991799158701441232912389366487833916711923396286477570608356192279954798295461411151428967413342652507623514167496208348704035315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-108128168759 : Int) * (205139594452033585221759332150027561204405734692200157375784502388480422053085777292932182342206391672825684820514765853353796 : Int) * (428542735991799158701441232912389366487833916711923396286477570608356192279954798295461411151428967413342652507623514167496208348704035315 : Int) = (-22181368688062307633594201505601314444411184575105599537735185254278449653323604183832861190240252607207747962662365227442809900021259164 : Int) * 2090895086793 * 204956594282831740049895388702837251417445808822322168817979655788285842879370622277181298844768626248252195611482499341236955 := rfl
  have hBridge22 : (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogH0) = N3.frac (-22181368688062307633594201505601314444411184575105599537735185254278449653323604183832861190240252607207747962662365227442809900021259164) (428542735991799158701441232912389366487833916711923396286477570608356192279954798295461411151428967413342652507623514167496208348704035315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (428542735991799158701441232912389366487833916711923396286477570608356192279954798295461411151428967413342652507623514167496208348704035315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (428542735991799158701441232912389366487833916711923396286477570608356192279954798295461411151428967413342652507623514167496208348704035315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-22181368688062307633594201505601314444411184575105599537735185254278449653323604183832861190240252607207747962662365227442809900021259164 : Int) * (428542735991799158701441232912389366487833916711923396286477570608356192279954798295461411151428967413342652507623514167496208348704035315 : Int) = (-44362737376124615267188403011202628888822369150211199075470370508556899306647208367665722380480505214415495925324730454885619800042518328 : Int) * 1 * 428542735991799158701441232912389366487833916711923396286477570608356192279954798295461411151428967413342652507623514167496208348704035315 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogH0)) = N3.frac (-44362737376124615267188403011202628888822369150211199075470370508556899306647208367665722380480505214415495925324730454885619800042518328) (428542735991799158701441232912389366487833916711923396286477570608356192279954798295461411151428967413342652507623514167496208348704035315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6982113515579864313267072840502903578760439866456723658621157303034337972479909749631991655019085679628795746398776416229205062556586507498905938401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14598866845156938751011719608232371624080820225929888543571101201834087897227676541405590091330582866178954274188538832000565213055648940070737677425502006637993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108128168759 : Int) * (2554266308489648719127643457057145975566475137617846298213443777489606031014781448448467984640203220237025201253578184856866171136481 : Int) * (14598866845156938751011719608232371624080820225929888543571101201834087897227676541405590091330582866178954274188538832000565213055648940070737677425502006637993 : Int) = (276188138459796691106462022986657249552949514303120233783346688974954566289990476481338404958184513693844304941282840324804123612523592389397079 : Int) * 2090895086793 * 6982113515579864313267072840502903578760439866456723658621157303034337972479909749631991655019085679628795746398776416229205062556586507498905938401 := rfl
  have hBridge32 : ((-q11EdgeS002G022082P02LogY) * q11EdgeS002G022082P02LogP6) = N3.frac (276188138459796691106462022986657249552949514303120233783346688974954566289990476481338404958184513693844304941282840324804123612523592389397079) (14598866845156938751011719608232371624080820225929888543571101201834087897227676541405590091330582866178954274188538832000565213055648940070737677425502006637993) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2090895086793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-108128168759 : Int) * (-108128168759 : Int) * (4371842263975107003024849 : Int) = (11691700879174783600081 : Int) * 2090895086793 * 2090895086793 := rfl
  have hBridge37 : (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) = N3.frac (11691700879174783600081) (4371842263975107003024849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G022082P02LogY ^ 2) = (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogY) := pow_two q11EdgeS002G022082P02LogY
  have hBridge39 : (q11EdgeS002G022082P02LogY ^ 2) = N3.frac (11691700879174783600081) (4371842263975107003024849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4371842263975107003024849 - (11691700879174783600081 : Int) * 1) * (4371842263975107003024849 : Int) = (4360150563095932219424768 : Int) * 1 * 4371842263975107003024849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G022082P02LogY ^ 2)) = N3.frac (4360150563095932219424768) (4371842263975107003024849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14598866845156938751011719608232371624080820225929888543571101201834087897227676541405590091330582866178954274188538832000565213055648940070737677425502006637993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4371842263975107003024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14559824818015437825795358757709316262195980665529089784591928735630376113064813986357021986591405411050304664414328760379844460386944989916459732375724386942976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4360150563095932219424768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (276188138459796691106462022986657249552949514303120233783346688974954566289990476481338404958184513693844304941282840324804123612523592389397079 : Int) * 4371842263975107003024849 * (14559824818015437825795358757709316262195980665529089784591928735630376113064813986357021986591405411050304664414328760379844460386944989916459732375724386942976 : Int) = (276188138459796691106462022986657249552949514303120233783346688974954566289990476481338404958184513693844304941282840324804123612523592389397079 : Int) * 14598866845156938751011719608232371624080820225929888543571101201834087897227676541405590091330582866178954274188538832000565213055648940070737677425502006637993 * (4360150563095932219424768 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G022082P02LogY) * q11EdgeS002G022082P02LogP6) / ((1 : Rat) - (q11EdgeS002G022082P02LogY ^ 2))) = N3.frac (276188138459796691106462022986657249552949514303120233783346688974954566289990476481338404958184513693844304941282840324804123612523592389397079) (14559824818015437825795358757709316262195980665529089784591928735630376113064813986357021986591405411050304664414328760379844460386944989916459732375724386942976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14559824818015437825795358757709316262195980665529089784591928735630376113064813986357021986591405411050304664414328760379844460386944989916459732375724386942976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7279912409007718912897679378854658131097990332764544892295964367815188056532406993178510993295702705525152332207164380189922230193472494958229866187862193471488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (276188138459796691106462022986657249552949514303120233783346688974954566289990476481338404958184513693844304941282840324804123612523592389397079 : Int) * (7279912409007718912897679378854658131097990332764544892295964367815188056532406993178510993295702705525152332207164380189922230193472494958229866187862193471488 : Int) = (276188138459796691106462022986657249552949514303120233783346688974954566289990476481338404958184513693844304941282840324804123612523592389397079 : Int) * 1 * 14559824818015437825795358757709316262195980665529089784591928735630376113064813986357021986591405411050304664414328760379844460386944989916459732375724386942976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G022082P02LogY) * q11EdgeS002G022082P02LogP6) / ((1 : Rat) - (q11EdgeS002G022082P02LogY ^ 2)))) = N3.frac (276188138459796691106462022986657249552949514303120233783346688974954566289990476481338404958184513693844304941282840324804123612523592389397079) (7279912409007718912897679378854658131097990332764544892295964367815188056532406993178510993295702705525152332207164380189922230193472494958229866187862193471488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G022082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G022082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G022082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G022082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((495691729509 : Int) * 1099511627776 - (991383459017 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G022082P02LogUp - q11EdgeS002G022082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (991383459017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (991383459017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (991383459017 : Int) = (1 : Int) * 1099511627776 * (991383459017 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G022082P02LogUp - q11EdgeS002G022082P02LogDown) / q11EdgeS002G022082P02LogDown) = N3.frac (1) (991383459017) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (428542735991799158701441232912389366487833916711923396286477570608356192279954798295461411151428967413342652507623514167496208348704035315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7279912409007718912897679378854658131097990332764544892295964367815188056532406993178510993295702705525152332207164380189922230193472494958229866187862193471488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (400395182495424540209372365837006197210389468302049969076278040229835343109282384624818104631263648803883378271394040910445722660640987222702642640332420640931840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-44362737376124615267188403011202628888822369150211199075470370508556899306647208367665722380480505214415495925324730454885619800042518328 : Int) * 7279912409007718912897679378854658131097990332764544892295964367815188056532406993178510993295702705525152332207164380189922230193472494958229866187862193471488 - (276188138459796691106462022986657249552949514303120233783346688974954566289990476481338404958184513693844304941282840324804123612523592389397079 : Int) * 428542735991799158701441232912389366487833916711923396286477570608356192279954798295461411151428967413342652507623514167496208348704035315) * (400395182495424540209372365837006197210389468302049969076278040229835343109282384624818104631263648803883378271394040910445722660640987222702642640332420640931840 : Int) = (-41448903075211450877127541147943096489644753739467570481169305287582963630483512633589917860891614407170612198069836447517803699073730517706003408678510757656753 : Int) * 428542735991799158701441232912389366487833916711923396286477570608356192279954798295461411151428967413342652507623514167496208348704035315 * 7279912409007718912897679378854658131097990332764544892295964367815188056532406993178510993295702705525152332207164380189922230193472494958229866187862193471488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082P02LogY) * q11EdgeS002G022082P02LogP6) / ((1 : Rat) - (q11EdgeS002G022082P02LogY ^ 2))))) = N3.frac (-41448903075211450877127541147943096489644753739467570481169305287582963630483512633589917860891614407170612198069836447517803699073730517706003408678510757656753) (400395182495424540209372365837006197210389468302049969076278040229835343109282384624818104631263648803883378271394040910445722660640987222702642640332420640931840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G022082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (400395182495424540209372365837006197210389468302049969076278040229835343109282384624818104631263648803883378271394040910445722660640987222702642640332420640931840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (38184660195867971440255390723896617623366305189328190715434841177924665747574079954606829131246914749515855624331859675449917093338106844206108345063440384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-41448903075211450877127541147943096489644753739467570481169305287582963630483512633589917860891614407170612198069836447517803699073730517706003408678510757656753 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 400395182495424540209372365837006197210389468302049969076278040229835343109282384624818104631263648803883378271394040910445722660640987222702642640332420640931840) * (38184660195867971440255390723896617623366305189328190715434841177924665747574079954606829131246914749515855624331859675449917093338106844206108345063440384000000000000000000000 : Int) = (48982303680206787464492029329336090916834774984636228965605575444652028472234208183643827821966344424521109603853232593437228048949817388453703517594049638983123033091426201631 : Int) * 400395182495424540209372365837006197210389468302049969076278040229835343109282384624818104631263648803883378271394040910445722660640987222702642640332420640931840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082P02LogY) * q11EdgeS002G022082P02LogP6) / ((1 : Rat) - (q11EdgeS002G022082P02LogY ^ 2))))) + ((q11EdgeS002G022082P02LogK : Rat) * L2.lo)) = N3.frac (48982303680206787464492029329336090916834774984636228965605575444652028472234208183643827821966344424521109603853232593437228048949817388453703517594049638983123033091426201631) (38184660195867971440255390723896617623366305189328190715434841177924665747574079954606829131246914749515855624331859675449917093338106844206108345063440384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (428542735991799158701441232912389366487833916711923396286477570608356192279954798295461411151428967413342652507623514167496208348704035315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7279912409007718912897679378854658131097990332764544892295964367815188056532406993178510993295702705525152332207164380189922230193472494958229866187862193471488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (400395182495424540209372365837006197210389468302049969076278040229835343109282384624818104631263648803883378271394040910445722660640987222702642640332420640931840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-44362737376124615267188403011202628888822369150211199075470370508556899306647208367665722380480505214415495925324730454885619800042518328 : Int) * 7279912409007718912897679378854658131097990332764544892295964367815188056532406993178510993295702705525152332207164380189922230193472494958229866187862193471488 + (276188138459796691106462022986657249552949514303120233783346688974954566289990476481338404958184513693844304941282840324804123612523592389397079 : Int) * 428542735991799158701441232912389366487833916711923396286477570608356192279954798295461411151428967413342652507623514167496208348704035315) * (400395182495424540209372365837006197210389468302049969076278040229835343109282384624818104631263648803883378271394040910445722660640987222702642640332420640931840 : Int) = (-41448903075211420496432310570307074778822225207170119656722731944357247462347725388587625961939201459946066797773330124644260157961294789252406031083347923978063 : Int) * 428542735991799158701441232912389366487833916711923396286477570608356192279954798295461411151428967413342652507623514167496208348704035315 * 7279912409007718912897679378854658131097990332764544892295964367815188056532406993178510993295702705525152332207164380189922230193472494958229866187862193471488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P02LogY) * q11EdgeS002G022082P02LogP6) / ((1 : Rat) - (q11EdgeS002G022082P02LogY ^ 2))))) = N3.frac (-41448903075211420496432310570307074778822225207170119656722731944357247462347725388587625961939201459946066797773330124644260157961294789252406031083347923978063) (400395182495424540209372365837006197210389468302049969076278040229835343109282384624818104631263648803883378271394040910445722660640987222702642640332420640931840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (400395182495424540209372365837006197210389468302049969076278040229835343109282384624818104631263648803883378271394040910445722660640987222702642640332420640931840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (991383459017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (57199311785060648601338909405286599601484209757435709868039720032833620444183197803545443518751949829126196895913434415777960380091569603243234662904631520133120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-41448903075211420496432310570307074778822225207170119656722731944357247462347725388587625961939201459946066797773330124644260157961294789252406031083347923978063 : Int) * 991383459017 + (1 : Int) * 400395182495424540209372365837006197210389468302049969076278040229835343109282384624818104631263648803883378271394040910445722660640987222702642640332420640931840) * (57199311785060648601338909405286599601484209757435709868039720032833620444183197803545443518751949829126196895913434415777960380091569603243234662904631520133120 : Int) = (-5921271867829649329544788402112763049497455979284153621099459440648737808832094521851945462525655980845180767552628804735313901139979604152165153637712302742649 : Int) * 400395182495424540209372365837006197210389468302049969076278040229835343109282384624818104631263648803883378271394040910445722660640987222702642640332420640931840 * 991383459017 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P02LogY) * q11EdgeS002G022082P02LogP6) / ((1 : Rat) - (q11EdgeS002G022082P02LogY ^ 2))))) + ((q11EdgeS002G022082P02LogUp - q11EdgeS002G022082P02LogDown) / q11EdgeS002G022082P02LogDown)) = N3.frac (-5921271867829649329544788402112763049497455979284153621099459440648737808832094521851945462525655980845180767552628804735313901139979604152165153637712302742649) (57199311785060648601338909405286599601484209757435709868039720032833620444183197803545443518751949829126196895913434415777960380091569603243234662904631520133120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G022082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (57199311785060648601338909405286599601484209757435709868039720032833620444183197803545443518751949829126196895913434415777960380091569603243234662904631520133120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5454951456552567348607912960556659660480900741332598673633548739703523678224868564943832733035273535645122232047408525064273870476872406315158335009062912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5921271867829649329544788402112763049497455979284153621099459440648737808832094521851945462525655980845180767552628804735313901139979604152165153637712302742649 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 57199311785060648601338909405286599601484209757435709868039720032833620444183197803545443518751949829126196895913434415777960380091569603243234662904631520133120) * (5454951456552567348607912960556659660480900741332598673633548739703523678224868564943832733035273535645122232047408525064273870476872406315158335009062912000000000000000000000 : Int) = (6997471954320758128776369832699963881842622985281967323388810660691402339660453494818702075575316334089149110987037036227345078797922114639473574164019837452579054978907694807 : Int) * 57199311785060648601338909405286599601484209757435709868039720032833620444183197803545443518751949829126196895913434415777960380091569603243234662904631520133120 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P02LogY) * q11EdgeS002G022082P02LogP6) / ((1 : Rat) - (q11EdgeS002G022082P02LogY ^ 2))))) + ((q11EdgeS002G022082P02LogUp - q11EdgeS002G022082P02LogDown) / q11EdgeS002G022082P02LogDown)) + ((q11EdgeS002G022082P02LogK : Rat) * L2.hi)) = N3.frac (6997471954320758128776369832699963881842622985281967323388810660691402339660453494818702075575316334089149110987037036227345078797922114639473574164019837452579054978907694807) (5454951456552567348607912960556659660480900741332598673633548739703523678224868564943832733035273535645122232047408525064273870476872406315158335009062912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (38184660195867971440255390723896617623366305189328190715434841177924665747574079954606829131246914749515855624331859675449917093338106844206108345063440384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1410425342935 : Int) * 38184660195867971440255390723896617623366305189328190715434841177924665747574079954606829131246914749515855624331859675449917093338106844206108345063440384000000000000000000000 ≤ (48982303680206787464492029329336090916834774984636228965605575444652028472234208183643827821966344424521109603853232593437228048949817388453703517594049638983123033091426201631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28992348762307643141554102430746019217982009114958108708870780789112795215239257013814227546856895638162577616957510189420574473609881837662355795950664466432336384677596102656 rfl
  have hInt115 : (48982303680206787464492029329336090916834774984636228965605575444652028472234208183643827821966344424521109603853232593437228048949817388453703517594049638983123033091426201631 : Int) * 1099511627776 < ((1410425342935 : Int)+1) * 38184660195867971440255390723896617623366305189328190715434841177924665747574079954606829131246914749515855624331859675449917093338106844206108345063440384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9192311433560328298701288293150598405384296074370082006564060388811870532334822940792601584390019111353278007374349486029342619728225006543752549112775917567663615322403897343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082P02LogY) * q11EdgeS002G022082P02LogP6) / ((1 : Rat) - (q11EdgeS002G022082P02LogY ^ 2))))) + ((q11EdgeS002G022082P02LogK : Rat) * L2.lo))) = N3.frac (1410425342935) 1099511627776 := root129_rdn_cert (1410425342935 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5454951456552567348607912960556659660480900741332598673633548739703523678224868564943832733035273535645122232047408525064273870476872406315158335009062912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1410425342937 : Int)-1) * 5454951456552567348607912960556659660480900741332598673633548739703523678224868564943832733035273535645122232047408525064273870476872406315158335009062912000000000000000000000 < (6997471954320758128776369832699963881842622985281967323388810660691402339660453494818702075575316334089149110987037036227345078797922114639473574164019837452579054978907694807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4737179625738322239752337648778374032641268183216283690452821260293703788027631053908021483644633189036439363658444382799520099942942162521777563441336317182596863696392159231 rfl
  have hInt119 : (6997471954320758128776369832699963881842622985281967323388810660691402339660453494818702075575316334089149110987037036227345078797922114639473574164019837452579054978907694807 : Int) * 1099511627776 ≤ (1410425342937 : Int) * 5454951456552567348607912960556659660480900741332598673633548739703523678224868564943832733035273535645122232047408525064273870476872406315158335009062912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 717771830814245108855575311778285627839632558116314983180727479409819890197237511035811249390640346608682868388964142264753770533930243793380771567726594817403136303607840768 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P02LogY) * q11EdgeS002G022082P02LogP6) / ((1 : Rat) - (q11EdgeS002G022082P02LogY ^ 2))))) + ((q11EdgeS002G022082P02LogUp - q11EdgeS002G022082P02LogDown) / q11EdgeS002G022082P02LogDown)) + ((q11EdgeS002G022082P02LogK : Rat) * L2.hi))) = N3.frac (1410425342937) 1099511627776 := root129_rup_cert (1410425342937 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G022082P02LogPositive.lo = N3.frac (1410425342935) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G022082P02LogPositive.hi = N3.frac (1410425342937) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1410425342935 : Int) * 1099511627776 = (1410425342935 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082P02LogY) * q11EdgeS002G022082P02LogP6) / ((1 : Rat) - (q11EdgeS002G022082P02LogY ^ 2))))) + ((q11EdgeS002G022082P02LogK : Rat) * L2.lo))) = q11EdgeS002G022082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1410425342937 : Int) * 1099511627776 = (1410425342937 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G022082P02LogY * q11EdgeS002G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P02LogY) * q11EdgeS002G022082P02LogP6) / ((1 : Rat) - (q11EdgeS002G022082P02LogY ^ 2))))) + ((q11EdgeS002G022082P02LogUp - q11EdgeS002G022082P02LogDown) / q11EdgeS002G022082P02LogDown)) + ((q11EdgeS002G022082P02LogK : Rat) * L2.hi))) = q11EdgeS002G022082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G022082P02LogValue : QI := ⟨((1410425342935 : Rat) / 1099511627776), ((1410425342937 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G022082P02LogValue_exact : logI q11EdgeS002G022082P02LogArgument = q11EdgeS002G022082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G022082P02LogArgument q11EdgeS002G022082P02LogK q11EdgeS002G022082P02LogPositive q11EdgeS002G022082P02LogValue q11EdgeS002G022082P02LogK_exact q11EdgeS002G022082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P02LogArgument = N3.frac (91288431278014745035547621189092269418138921) (25311268500262949416796221301077248025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25311268500262949416796221301077248025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25311268500262949416796221301077248024999999 rfl
  have hInt7 : (0 : Int) * 25311268500262949416796221301077248025000000 < (91288431278014745035547621189092269418138921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91288431278014745035547621189092269418138920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G022082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082P02LogPositive.lo = N3.frac (1410425342935) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G022082P02LogPositive.hi = N3.frac (1410425342937) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G022082P02LogValue.lo = N3.frac (1410425342935) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G022082P02LogValue.hi = N3.frac (1410425342937) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1410425342935 : Int) * 1099511627776 = (1410425342935 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G022082P02LogPositive.lo = q11EdgeS002G022082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1410425342937 : Int) * 1099511627776 = (1410425342937 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G022082P02LogPositive.hi = q11EdgeS002G022082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G022082P02AtanMagnitude : Rat := ((9511823929590168864589 : Rat) / 902018187450000000000)
def q11EdgeS002G022082P02AtanReduced : Rat := ((902018187450000000000 : Rat) / 9511823929590168864589)
def q11EdgeS002G022082P02AtanRatio : Rat := ((902018187450000000000 : Rat) / 9511823929590168864589)
def q11EdgeS002G022082P02AtanDown : Rat := ((104268066031 : Rat) / 1099511627776)
def q11EdgeS002G022082P02AtanUp : Rat := ((6516754127 : Rat) / 68719476736)
def q11EdgeS002G022082P02AtanIndex : Nat := 0
theorem q11EdgeS002G022082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G022082P02AtanArgument = q11EdgeS002G022082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G022082P02AtanArgument = N3.frac (9511823929590168864589) (902018187450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt5 : (0 : Int) * 902018187450000000000 ≤ (9511823929590168864589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9511823929590168864589 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G022082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G022082P02AtanMagnitude = N3.frac (9511823929590168864589) (902018187450000000000) := rfl
  have hInt8 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9511823929590168864589 : Int) * 902018187450000000000 = (9511823929590168864589 : Int) * 902018187450000000000 := rfl
  have hBridge11 : q11EdgeS002G022082P02AtanArgument = q11EdgeS002G022082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G022082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G022082P02AtanMagnitude = q11EdgeS002G022082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G022082P02AtanMagnitude = N3.frac (9511823929590168864589) (902018187450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt5 : (1 : Int) * 902018187450000000000 < (9511823929590168864589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8609805742140168864588 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G022082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9511823929590168864589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9511823929590168864589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 902018187450000000000 * (9511823929590168864589 : Int) = (902018187450000000000 : Int) * 1 * (9511823929590168864589 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G022082P02AtanMagnitude) = N3.frac (902018187450000000000) (9511823929590168864589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G022082P02AtanReduced = N3.frac (902018187450000000000) (9511823929590168864589) := rfl
  have hInt14 : (9511823929590168864589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9511823929590168864589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (902018187450000000000 : Int) * 9511823929590168864589 = (902018187450000000000 : Int) * 9511823929590168864589 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G022082P02AtanMagnitude) = q11EdgeS002G022082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G022082P02AtanIndex_exact : atIdx q11EdgeS002G022082P02AtanReduced = q11EdgeS002G022082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G022082P02AtanReduced = N3.frac (902018187450000000000) (9511823929590168864589) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9511823929590168864589 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9511823929590168864588 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (902018187450000000000 : Int) * 8 < (1 : Int) * 9511823929590168864589 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2295678429990168864588 rfl
  have hBridge13 : q11EdgeS002G022082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G022082P02AtanIndex]
theorem q11EdgeS002G022082P02AtanRatio_exact : (q11EdgeS002G022082P02AtanReduced - (q11EdgeS002G022082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G022082P02AtanReduced * ((q11EdgeS002G022082P02AtanIndex : Rat) / 4)) = q11EdgeS002G022082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G022082P02AtanReduced = N3.frac (902018187450000000000) (9511823929590168864589) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G022082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G022082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G022082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G022082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9511823929590168864589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9511823929590168864589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((902018187450000000000 : Int) * 1 - (0 : Int) * 9511823929590168864589) * (9511823929590168864589 : Int) = (902018187450000000000 : Int) * 9511823929590168864589 * 1 := rfl
  have hBridge16 : (q11EdgeS002G022082P02AtanReduced - ((q11EdgeS002G022082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (902018187450000000000) (9511823929590168864589) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9511823929590168864589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (902018187450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9511823929590168864589 * 1 := rfl
  have hBridge22 : (q11EdgeS002G022082P02AtanReduced * ((q11EdgeS002G022082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G022082P02AtanReduced * ((q11EdgeS002G022082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9511823929590168864589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9511823929590168864589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (902018187450000000000 : Int) * 1 * (9511823929590168864589 : Int) = (902018187450000000000 : Int) * 9511823929590168864589 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082P02AtanReduced - ((q11EdgeS002G022082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082P02AtanReduced * ((q11EdgeS002G022082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (902018187450000000000) (9511823929590168864589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G022082P02AtanRatio = N3.frac (902018187450000000000) (9511823929590168864589) := rfl
  have hInt35 : (9511823929590168864589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9511823929590168864589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (902018187450000000000 : Int) * 9511823929590168864589 = (902018187450000000000 : Int) * 9511823929590168864589 := rfl
  have hBridge38 : ((q11EdgeS002G022082P02AtanReduced - ((q11EdgeS002G022082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082P02AtanReduced * ((q11EdgeS002G022082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G022082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G022082P02AtanDown_exact : rdn q11EdgeS002G022082P02AtanRatio = q11EdgeS002G022082P02AtanDown := by
  have hBridge1 : q11EdgeS002G022082P02AtanRatio = N3.frac (902018187450000000000) (9511823929590168864589) := rfl
  have hInt2 : 0 < (9511823929590168864589 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (104268066031 : Int) * 9511823929590168864589 ≤ (902018187450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 952972669793850323741 rfl
  have hInt4 : (902018187450000000000 : Int) * 1099511627776 < ((104268066031 : Int)+1) * 9511823929590168864589 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8558851259796318540847 rfl
  have hBridge5 : (rdn q11EdgeS002G022082P02AtanRatio) = N3.frac (104268066031) 1099511627776 := root129_rdn_cert (104268066031 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082P02AtanDown = N3.frac (104268066031) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104268066031 : Int) * 1099511627776 = (104268066031 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G022082P02AtanRatio) = q11EdgeS002G022082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G022082P02AtanUp_exact : rup q11EdgeS002G022082P02AtanRatio = q11EdgeS002G022082P02AtanUp := by
  have hBridge1 : q11EdgeS002G022082P02AtanRatio = N3.frac (902018187450000000000) (9511823929590168864589) := rfl
  have hInt2 : 0 < (9511823929590168864589 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((104268066032 : Int)-1) * 9511823929590168864589 < (902018187450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 952972669793850323740 rfl
  have hInt4 : (902018187450000000000 : Int) * 1099511627776 ≤ (104268066032 : Int) * 9511823929590168864589 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8558851259796318540848 rfl
  have hBridge5 : (rup q11EdgeS002G022082P02AtanRatio) = N3.frac (104268066032) 1099511627776 := root129_rup_cert (104268066032 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082P02AtanUp = N3.frac (6516754127) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104268066032 : Int) * 68719476736 = (6516754127 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G022082P02AtanRatio) = q11EdgeS002G022082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G022082P02AtanH0 : Rat := ((8920818116796060934361142779925986548401753735703605573317256341945143496360028163889719745567345983993672571494954931319013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G022082P02AtanH1 : Rat := ((2453838201270259201766846484538427001456927499736806938703392808534555740045637951972612787055762107 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G022082P02AtanH2 : Rat := ((1216614471761058006165082137726312976590507340399930552714681784516033129893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G022082P02AtanH3 : Rat := ((143684079352829977275045162134884916899951652158975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G022082P02AtanH4 : Rat := ((13200337549416316136931287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G022082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082P02AtanP1 : Rat := ((10871829593844976092961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G022082P02AtanP2 : Rat := ((118196678717603417835375822187421636513747521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G022082P02AtanP3 : Rat := ((1285014149576227495844349981789912386341660241237932030258979299681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G022082P02AtanP4 : Rat := ((13970454859872364734129411417156840302106042485175544451399483145165822017465227333645441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G022082P02AtanP5 : Rat := ((151884404585035743483780677628898435909839265955876134645645357435288016118266409657188668530394901317429840801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G022082P02AtanP6 : Rat := ((1651261364611115171737694983582909899371896069333871437087880160820567020450907739618242295849671468641203207311227642523261206701761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G022082P02AtanH6_exact : hsum (-q11EdgeS002G022082P02AtanDown ^ 2) 6 0 = q11EdgeS002G022082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G022082P02AtanDown = N3.frac (104268066031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104268066031 : Int) * (104268066031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10871829593844976092961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P02AtanDown ^ 2) = (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) := pow_two q11EdgeS002G022082P02AtanDown
  have hBridge8 : (q11EdgeS002G022082P02AtanDown ^ 2) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P02AtanDown ^ 2)) = N3.frac (-10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G022082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G022082P02AtanH5_exact : hsum (-q11EdgeS002G022082P02AtanDown ^ 2) 5 1 = q11EdgeS002G022082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G022082P02AtanDown = N3.frac (104268066031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104268066031 : Int) * (104268066031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10871829593844976092961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P02AtanDown ^ 2) = (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) := pow_two q11EdgeS002G022082P02AtanDown
  have hBridge8 : (q11EdgeS002G022082P02AtanDown ^ 2) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P02AtanDown ^ 2)) = N3.frac (-10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10871829593844976092961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P02AtanDown ^ 2)) * q11EdgeS002G022082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082P02AtanDown ^ 2)) * q11EdgeS002G022082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082P02AtanDown ^ 2)) * q11EdgeS002G022082P02AtanH6)) = q11EdgeS002G022082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P02AtanDown ^ 2) 5 0 q11EdgeS002G022082P02AtanH6 q11EdgeS002G022082P02AtanH5 q11EdgeS002G022082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_127d12be7145fccd : q11EdgeS002G022082P02AtanH4 = N3.frac (13200337549416316136931287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G022082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P02AtanH4_exact : hsum (-q11EdgeS002G022082P02AtanDown ^ 2) 4 2 = q11EdgeS002G022082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G022082P02AtanDown = N3.frac (104268066031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104268066031 : Int) * (104268066031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10871829593844976092961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P02AtanDown ^ 2) = (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) := pow_two q11EdgeS002G022082P02AtanDown
  have hBridge8 : (q11EdgeS002G022082P02AtanDown ^ 2) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P02AtanDown ^ 2)) = N3.frac (-10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P02AtanH4 = N3.frac (13200337549416316136931287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_127d12be7145fccd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10871829593844976092961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10871829593844976092961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P02AtanDown ^ 2)) * q11EdgeS002G022082P02AtanH5) = N3.frac (-10871829593844976092961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10871829593844976092961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13200337549416316136931287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082P02AtanDown ^ 2)) * q11EdgeS002G022082P02AtanH5)) = N3.frac (13200337549416316136931287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13200337549416316136931287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13200337549416316136931287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082P02AtanDown ^ 2)) * q11EdgeS002G022082P02AtanH5)) = q11EdgeS002G022082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P02AtanDown ^ 2) 4 1 q11EdgeS002G022082P02AtanH5 q11EdgeS002G022082P02AtanH4 q11EdgeS002G022082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_26a0847c8fac4090 : q11EdgeS002G022082P02AtanH3 = N3.frac (143684079352829977275045162134884916899951652158975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G022082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P02AtanH3_exact : hsum (-q11EdgeS002G022082P02AtanDown ^ 2) 3 3 = q11EdgeS002G022082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G022082P02AtanDown = N3.frac (104268066031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104268066031 : Int) * (104268066031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10871829593844976092961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P02AtanDown ^ 2) = (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) := pow_two q11EdgeS002G022082P02AtanDown
  have hBridge8 : (q11EdgeS002G022082P02AtanDown ^ 2) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P02AtanDown ^ 2)) = N3.frac (-10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P02AtanH3 = N3.frac (143684079352829977275045162134884916899951652158975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_26a0847c8fac4090
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P02AtanH4 = N3.frac (13200337549416316136931287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_127d12be7145fccd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10871829593844976092961 : Int) * (13200337549416316136931287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-143511820418487375302805186289586006569381370807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P02AtanDown ^ 2)) * q11EdgeS002G022082P02AtanH4) = N3.frac (-143511820418487375302805186289586006569381370807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-143511820418487375302805186289586006569381370807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143684079352829977275045162134884916899951652158975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082P02AtanDown ^ 2)) * q11EdgeS002G022082P02AtanH4)) = N3.frac (143684079352829977275045162134884916899951652158975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143684079352829977275045162134884916899951652158975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143684079352829977275045162134884916899951652158975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082P02AtanDown ^ 2)) * q11EdgeS002G022082P02AtanH4)) = q11EdgeS002G022082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P02AtanDown ^ 2) 3 2 q11EdgeS002G022082P02AtanH4 q11EdgeS002G022082P02AtanH3 q11EdgeS002G022082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d029675c9be81943 : q11EdgeS002G022082P02AtanH2 = N3.frac (1216614471761058006165082137726312976590507340399930552714681784516033129893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G022082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P02AtanH2_exact : hsum (-q11EdgeS002G022082P02AtanDown ^ 2) 2 4 = q11EdgeS002G022082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G022082P02AtanDown = N3.frac (104268066031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104268066031 : Int) * (104268066031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10871829593844976092961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P02AtanDown ^ 2) = (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) := pow_two q11EdgeS002G022082P02AtanDown
  have hBridge8 : (q11EdgeS002G022082P02AtanDown ^ 2) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P02AtanDown ^ 2)) = N3.frac (-10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P02AtanH2 = N3.frac (1216614471761058006165082137726312976590507340399930552714681784516033129893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d029675c9be81943
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P02AtanH3 = N3.frac (143684079352829977275045162134884916899951652158975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_26a0847c8fac4090
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10871829593844976092961 : Int) * (143684079352829977275045162134884916899951652158975 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1562108826072466847228606057705910975587800026974677052718262595950474975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P02AtanDown ^ 2)) * q11EdgeS002G022082P02AtanH3) = N3.frac (-1562108826072466847228606057705910975587800026974677052718262595950474975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1562108826072466847228606057705910975587800026974677052718262595950474975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216614471761058006165082137726312976590507340399930552714681784516033129893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082P02AtanDown ^ 2)) * q11EdgeS002G022082P02AtanH3)) = N3.frac (1216614471761058006165082137726312976590507340399930552714681784516033129893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216614471761058006165082137726312976590507340399930552714681784516033129893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216614471761058006165082137726312976590507340399930552714681784516033129893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082P02AtanDown ^ 2)) * q11EdgeS002G022082P02AtanH3)) = q11EdgeS002G022082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P02AtanDown ^ 2) 2 3 q11EdgeS002G022082P02AtanH3 q11EdgeS002G022082P02AtanH2 q11EdgeS002G022082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_81b6306069c7eaf9 : q11EdgeS002G022082P02AtanH1 = N3.frac (2453838201270259201766846484538427001456927499736806938703392808534555740045637951972612787055762107) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G022082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P02AtanH1_exact : hsum (-q11EdgeS002G022082P02AtanDown ^ 2) 1 5 = q11EdgeS002G022082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G022082P02AtanDown = N3.frac (104268066031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104268066031 : Int) * (104268066031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10871829593844976092961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P02AtanDown ^ 2) = (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) := pow_two q11EdgeS002G022082P02AtanDown
  have hBridge8 : (q11EdgeS002G022082P02AtanDown ^ 2) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P02AtanDown ^ 2)) = N3.frac (-10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P02AtanH1 = N3.frac (2453838201270259201766846484538427001456927499736806938703392808534555740045637951972612787055762107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_81b6306069c7eaf9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P02AtanH2 = N3.frac (1216614471761058006165082137726312976590507340399930552714681784516033129893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d029675c9be81943
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10871829593844976092961 : Int) * (1216614471761058006165082137726312976590507340399930552714681784516033129893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-13226825218391943399403586087405690909196223585127010585440248500108043231001883303908423355983173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P02AtanDown ^ 2)) * q11EdgeS002G022082P02AtanH2) = N3.frac (-13226825218391943399403586087405690909196223585127010585440248500108043231001883303908423355983173) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-13226825218391943399403586087405690909196223585127010585440248500108043231001883303908423355983173 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2453838201270259201766846484538427001456927499736806938703392808534555740045637951972612787055762107 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082P02AtanDown ^ 2)) * q11EdgeS002G022082P02AtanH2)) = N3.frac (2453838201270259201766846484538427001456927499736806938703392808534555740045637951972612787055762107) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2453838201270259201766846484538427001456927499736806938703392808534555740045637951972612787055762107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2453838201270259201766846484538427001456927499736806938703392808534555740045637951972612787055762107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082P02AtanDown ^ 2)) * q11EdgeS002G022082P02AtanH2)) = q11EdgeS002G022082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P02AtanDown ^ 2) 1 4 q11EdgeS002G022082P02AtanH2 q11EdgeS002G022082P02AtanH1 q11EdgeS002G022082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f523152b102d8741 : q11EdgeS002G022082P02AtanH0 = N3.frac (8920818116796060934361142779925986548401753735703605573317256341945143496360028163889719745567345983993672571494954931319013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G022082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P02AtanH0_exact : hsum (-q11EdgeS002G022082P02AtanDown ^ 2) 0 6 = q11EdgeS002G022082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G022082P02AtanDown = N3.frac (104268066031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104268066031 : Int) * (104268066031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10871829593844976092961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P02AtanDown ^ 2) = (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) := pow_two q11EdgeS002G022082P02AtanDown
  have hBridge8 : (q11EdgeS002G022082P02AtanDown ^ 2) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P02AtanDown ^ 2)) = N3.frac (-10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P02AtanH0 = N3.frac (8920818116796060934361142779925986548401753735703605573317256341945143496360028163889719745567345983993672571494954931319013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f523152b102d8741
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P02AtanH1 = N3.frac (2453838201270259201766846484538427001456927499736806938703392808534555740045637951972612787055762107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_81b6306069c7eaf9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10871829593844976092961 : Int) * (2453838201270259201766846484538427001456927499736806938703392808534555740045637951972612787055762107 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-26677710775077328796617151064449596150676836449653898640978328468200513928326575502001403548331601931731919390615133228827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P02AtanDown ^ 2)) * q11EdgeS002G022082P02AtanH1) = N3.frac (-26677710775077328796617151064449596150676836449653898640978328468200513928326575502001403548331601931731919390615133228827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-26677710775077328796617151064449596150676836449653898640978328468200513928326575502001403548331601931731919390615133228827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8920818116796060934361142779925986548401753735703605573317256341945143496360028163889719745567345983993672571494954931319013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082P02AtanDown ^ 2)) * q11EdgeS002G022082P02AtanH1)) = N3.frac (8920818116796060934361142779925986548401753735703605573317256341945143496360028163889719745567345983993672571494954931319013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8920818116796060934361142779925986548401753735703605573317256341945143496360028163889719745567345983993672571494954931319013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8920818116796060934361142779925986548401753735703605573317256341945143496360028163889719745567345983993672571494954931319013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082P02AtanDown ^ 2)) * q11EdgeS002G022082P02AtanH1)) = q11EdgeS002G022082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P02AtanDown ^ 2) 0 5 q11EdgeS002G022082P02AtanH1 q11EdgeS002G022082P02AtanH0 q11EdgeS002G022082P02AtanH1_exact hBridge33
theorem q11EdgeS002G022082P02AtanP0_exact : (q11EdgeS002G022082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G022082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G022082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c14207edd8bec825 : q11EdgeS002G022082P02AtanP1 = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G022082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P02AtanP1_exact : (q11EdgeS002G022082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G022082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G022082P02AtanP1 = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c14207edd8bec825
  have hBridge2 : q11EdgeS002G022082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082P02AtanDown = N3.frac (104268066031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104268066031 : Int) * (104268066031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10871829593844976092961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P02AtanDown ^ 2) = (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) := pow_two q11EdgeS002G022082P02AtanDown
  have hBridge10 : (q11EdgeS002G022082P02AtanDown ^ 2) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10871829593844976092961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10871829593844976092961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P02AtanP0 * (q11EdgeS002G022082P02AtanDown ^ 2)) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10871829593844976092961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10871829593844976092961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P02AtanP0 * (q11EdgeS002G022082P02AtanDown ^ 2)) = q11EdgeS002G022082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P02AtanDown ^ 2) 0 q11EdgeS002G022082P02AtanP0 q11EdgeS002G022082P02AtanP1 q11EdgeS002G022082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_eae55e30fcfd9fa7 : q11EdgeS002G022082P02AtanP2 = N3.frac (118196678717603417835375822187421636513747521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G022082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P02AtanP2_exact : (q11EdgeS002G022082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G022082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G022082P02AtanP2 = N3.frac (118196678717603417835375822187421636513747521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eae55e30fcfd9fa7
  have hBridge2 : q11EdgeS002G022082P02AtanP1 = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c14207edd8bec825
  have hBridge3 : q11EdgeS002G022082P02AtanDown = N3.frac (104268066031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104268066031 : Int) * (104268066031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10871829593844976092961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P02AtanDown ^ 2) = (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) := pow_two q11EdgeS002G022082P02AtanDown
  have hBridge10 : (q11EdgeS002G022082P02AtanDown ^ 2) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10871829593844976092961 : Int) * (10871829593844976092961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (118196678717603417835375822187421636513747521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P02AtanP1 * (q11EdgeS002G022082P02AtanDown ^ 2)) = N3.frac (118196678717603417835375822187421636513747521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118196678717603417835375822187421636513747521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (118196678717603417835375822187421636513747521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P02AtanP1 * (q11EdgeS002G022082P02AtanDown ^ 2)) = q11EdgeS002G022082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P02AtanDown ^ 2) 1 q11EdgeS002G022082P02AtanP1 q11EdgeS002G022082P02AtanP2 q11EdgeS002G022082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2f9d467474097a00 : q11EdgeS002G022082P02AtanP3 = N3.frac (1285014149576227495844349981789912386341660241237932030258979299681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G022082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P02AtanP3_exact : (q11EdgeS002G022082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G022082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G022082P02AtanP3 = N3.frac (1285014149576227495844349981789912386341660241237932030258979299681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f9d467474097a00
  have hBridge2 : q11EdgeS002G022082P02AtanP2 = N3.frac (118196678717603417835375822187421636513747521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eae55e30fcfd9fa7
  have hBridge3 : q11EdgeS002G022082P02AtanDown = N3.frac (104268066031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104268066031 : Int) * (104268066031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10871829593844976092961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P02AtanDown ^ 2) = (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) := pow_two q11EdgeS002G022082P02AtanDown
  have hBridge10 : (q11EdgeS002G022082P02AtanDown ^ 2) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118196678717603417835375822187421636513747521 : Int) * (10871829593844976092961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1285014149576227495844349981789912386341660241237932030258979299681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P02AtanP2 * (q11EdgeS002G022082P02AtanDown ^ 2)) = N3.frac (1285014149576227495844349981789912386341660241237932030258979299681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1285014149576227495844349981789912386341660241237932030258979299681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1285014149576227495844349981789912386341660241237932030258979299681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P02AtanP2 * (q11EdgeS002G022082P02AtanDown ^ 2)) = q11EdgeS002G022082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P02AtanDown ^ 2) 2 q11EdgeS002G022082P02AtanP2 q11EdgeS002G022082P02AtanP3 q11EdgeS002G022082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d385962a19674f16 : q11EdgeS002G022082P02AtanP4 = N3.frac (13970454859872364734129411417156840302106042485175544451399483145165822017465227333645441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G022082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P02AtanP4_exact : (q11EdgeS002G022082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G022082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G022082P02AtanP4 = N3.frac (13970454859872364734129411417156840302106042485175544451399483145165822017465227333645441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d385962a19674f16
  have hBridge2 : q11EdgeS002G022082P02AtanP3 = N3.frac (1285014149576227495844349981789912386341660241237932030258979299681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f9d467474097a00
  have hBridge3 : q11EdgeS002G022082P02AtanDown = N3.frac (104268066031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104268066031 : Int) * (104268066031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10871829593844976092961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P02AtanDown ^ 2) = (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) := pow_two q11EdgeS002G022082P02AtanDown
  have hBridge10 : (q11EdgeS002G022082P02AtanDown ^ 2) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1285014149576227495844349981789912386341660241237932030258979299681 : Int) * (10871829593844976092961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (13970454859872364734129411417156840302106042485175544451399483145165822017465227333645441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P02AtanP3 * (q11EdgeS002G022082P02AtanDown ^ 2)) = N3.frac (13970454859872364734129411417156840302106042485175544451399483145165822017465227333645441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13970454859872364734129411417156840302106042485175544451399483145165822017465227333645441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (13970454859872364734129411417156840302106042485175544451399483145165822017465227333645441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P02AtanP3 * (q11EdgeS002G022082P02AtanDown ^ 2)) = q11EdgeS002G022082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P02AtanDown ^ 2) 3 q11EdgeS002G022082P02AtanP3 q11EdgeS002G022082P02AtanP4 q11EdgeS002G022082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dbe75f5bcbb9d445 : q11EdgeS002G022082P02AtanP5 = N3.frac (151884404585035743483780677628898435909839265955876134645645357435288016118266409657188668530394901317429840801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G022082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P02AtanP5_exact : (q11EdgeS002G022082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G022082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G022082P02AtanP5 = N3.frac (151884404585035743483780677628898435909839265955876134645645357435288016118266409657188668530394901317429840801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dbe75f5bcbb9d445
  have hBridge2 : q11EdgeS002G022082P02AtanP4 = N3.frac (13970454859872364734129411417156840302106042485175544451399483145165822017465227333645441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d385962a19674f16
  have hBridge3 : q11EdgeS002G022082P02AtanDown = N3.frac (104268066031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104268066031 : Int) * (104268066031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10871829593844976092961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P02AtanDown ^ 2) = (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) := pow_two q11EdgeS002G022082P02AtanDown
  have hBridge10 : (q11EdgeS002G022082P02AtanDown ^ 2) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13970454859872364734129411417156840302106042485175544451399483145165822017465227333645441 : Int) * (10871829593844976092961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (151884404585035743483780677628898435909839265955876134645645357435288016118266409657188668530394901317429840801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P02AtanP4 * (q11EdgeS002G022082P02AtanDown ^ 2)) = N3.frac (151884404585035743483780677628898435909839265955876134645645357435288016118266409657188668530394901317429840801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (151884404585035743483780677628898435909839265955876134645645357435288016118266409657188668530394901317429840801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (151884404585035743483780677628898435909839265955876134645645357435288016118266409657188668530394901317429840801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P02AtanP4 * (q11EdgeS002G022082P02AtanDown ^ 2)) = q11EdgeS002G022082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P02AtanDown ^ 2) 4 q11EdgeS002G022082P02AtanP4 q11EdgeS002G022082P02AtanP5 q11EdgeS002G022082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_587e015ac0d54935 : q11EdgeS002G022082P02AtanP6 = N3.frac (1651261364611115171737694983582909899371896069333871437087880160820567020450907739618242295849671468641203207311227642523261206701761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G022082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P02AtanP6_exact : (q11EdgeS002G022082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G022082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G022082P02AtanP6 = N3.frac (1651261364611115171737694983582909899371896069333871437087880160820567020450907739618242295849671468641203207311227642523261206701761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_587e015ac0d54935
  have hBridge2 : q11EdgeS002G022082P02AtanP5 = N3.frac (151884404585035743483780677628898435909839265955876134645645357435288016118266409657188668530394901317429840801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dbe75f5bcbb9d445
  have hBridge3 : q11EdgeS002G022082P02AtanDown = N3.frac (104268066031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104268066031 : Int) * (104268066031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10871829593844976092961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P02AtanDown ^ 2) = (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanDown) := pow_two q11EdgeS002G022082P02AtanDown
  have hBridge10 : (q11EdgeS002G022082P02AtanDown ^ 2) = N3.frac (10871829593844976092961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (151884404585035743483780677628898435909839265955876134645645357435288016118266409657188668530394901317429840801 : Int) * (10871829593844976092961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1651261364611115171737694983582909899371896069333871437087880160820567020450907739618242295849671468641203207311227642523261206701761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P02AtanP5 * (q11EdgeS002G022082P02AtanDown ^ 2)) = N3.frac (1651261364611115171737694983582909899371896069333871437087880160820567020450907739618242295849671468641203207311227642523261206701761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1651261364611115171737694983582909899371896069333871437087880160820567020450907739618242295849671468641203207311227642523261206701761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1651261364611115171737694983582909899371896069333871437087880160820567020450907739618242295849671468641203207311227642523261206701761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P02AtanP5 * (q11EdgeS002G022082P02AtanDown ^ 2)) = q11EdgeS002G022082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P02AtanDown ^ 2) 5 q11EdgeS002G022082P02AtanP5 q11EdgeS002G022082P02AtanP6 q11EdgeS002G022082P02AtanP5_exact hBridge19
def q11EdgeS002G022082P02AtanSeries : QI := ⟨((14618371971464157127185743552536971790485433704081180768121710213567105088898969833694307773323812521854747178492206141370139557047186703611139279780248340044249 : Rat) / (45045 * 2 ^ 520)), ((14618371971605969455269695419298463450468397405274357640161799845143582721725435402373376582378959348895322341665958173895043125711494292565882931484677006517799 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G022082P02AtanShifted : QI := ⟨((14618371971464157127185743552536971790485433704081180768121710213567105088898969833694307773323812521854747178492206141370139557047186703611139279780248340044249 : Rat) / (45045 * 2 ^ 520)), ((14618371971605969455269695419298463450468397405274357640161799845143582721725435402373376582378959348895322341665958173895043125711494292565882931484677006517799 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G022082P02AtanPositive : QI := ⟨((4353451277752227226889870836258457509484557571749505626363288737575284563616530261964489733119480351368515282694040105616530646754980967029001417476230705836948193205462405557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4353451277754932082405484657159621563334948254063991753562840203836459063380818202656945039950754677105709857254353141268639494364136254334460421908490203613454493039922343499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G022082P02AtanValue : QI := ⟨((405787911037 : Rat) / 274877906944), ((811575822075 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_25e28e8808d7828a : q11EdgeS002G022082P02AtanSeries.lo = N3.frac (14618371971464157127185743552536971790485433704081180768121710213567105088898969833694307773323812521854747178492206141370139557047186703611139279780248340044249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f793dc704a965a6b : q11EdgeS002G022082P02AtanSeries.hi = N3.frac (14618371971605969455269695419298463450468397405274357640161799845143582721725435402373376582378959348895322341665958173895043125711494292565882931484677006517799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P02AtanSeries_exact : atser q11EdgeS002G022082P02AtanRatio = q11EdgeS002G022082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G022082P02AtanRatio q11EdgeS002G022082P02AtanDown q11EdgeS002G022082P02AtanUp q11EdgeS002G022082P02AtanH0 q11EdgeS002G022082P02AtanP6 q11EdgeS002G022082P02AtanSeries
    q11EdgeS002G022082P02AtanDown_exact q11EdgeS002G022082P02AtanUp_exact q11EdgeS002G022082P02AtanH0_exact q11EdgeS002G022082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P02AtanDown = N3.frac (104268066031) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G022082P02AtanUp = N3.frac (6516754127) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G022082P02AtanH0 = N3.frac (8920818116796060934361142779925986548401753735703605573317256341945143496360028163889719745567345983993672571494954931319013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f523152b102d8741
  have hBridge7 : q11EdgeS002G022082P02AtanP6 = N3.frac (1651261364611115171737694983582909899371896069333871437087880160820567020450907739618242295849671468641203207311227642523261206701761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_587e015ac0d54935
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (104268066031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104268066031 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G022082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (104268066031 : Int) * (8920818116796060934361142779925986548401753735703605573317256341945143496360028163889719745567345983993672571494954931319013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (930156452452632751664667192177941666721571836030544468163423295973689737058237624741472988232900550616474920770829529162139917409747403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanH0) = N3.frac (930156452452632751664667192177941666721571836030544468163423295973689737058237624741472988232900550616474920770829529162139917409747403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (104268066031 : Int) * (1651261364611115171737694983582909899371896069333871437087880160820567020450907739618242295849671468641203207311227642523261206701761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (172173828999710923363291885559960310350832424782973461187143950958253781231236175588403842435810581941937721867216065798287862953839955671980591 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanP6) = N3.frac (172173828999710923363291885559960310350832424782973461187143950958253781231236175588403842435810581941937721867216065798287862953839955671980591) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (172173828999710923363291885559960310350832424782973461187143950958253781231236175588403842435810581941937721867216065798287862953839955671980591 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (172173828999710923363291885559960310350832424782973461187143950958253781231236175588403842435810581941937721867216065798287862953839955671980591 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanP6) / (13 : Rat)) = N3.frac (172173828999710923363291885559960310350832424782973461187143950958253781231236175588403842435810581941937721867216065798287862953839955671980591) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((930156452452632751664667192177941666721571836030544468163423295973689737058237624741472988232900550616474920770829529162139917409747403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (172173828999710923363291885559960310350832424782973461187143950958253781231236175588403842435810581941937721867216065798287862953839955671980591 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14618371971464157127185743552536971790485433704081180768121710213567105088898969833694307773323812521854747178492206141370139557047186703611139279780248340044249 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanH0) - ((q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanP6) / (13 : Rat))) = N3.frac (14618371971464157127185743552536971790485433704081180768121710213567105088898969833694307773323812521854747178492206141370139557047186703611139279780248340044249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((930156452452632751664667192177941666721571836030544468163423295973689737058237624741472988232900550616474920770829529162139917409747403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (172173828999710923363291885559960310350832424782973461187143950958253781231236175588403842435810581941937721867216065798287862953839955671980591 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14618371971465350291820711549235879403252364229031912036825456219653131996479110532398240240020640160482827345825063769782679364383168838501409390673055165539879 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanH0) + ((q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanP6) / (13 : Rat))) = N3.frac (14618371971465350291820711549235879403252364229031912036825456219653131996479110532398240240020640160482827345825063769782679364383168838501409390673055165539879) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6516754127 : Int) * 1099511627776 - (104268066031 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G022082P02AtanUp - q11EdgeS002G022082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((14618371971465350291820711549235879403252364229031912036825456219653131996479110532398240240020640160482827345825063769782679364383168838501409390673055165539879 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14618371971605969455269695419298463450468397405274357640161799845143582721725435402373376582378959348895322341665958173895043125711494292565882931484677006517799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanH0) + ((q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G022082P02AtanUp - q11EdgeS002G022082P02AtanDown)) = N3.frac (14618371971605969455269695419298463450468397405274357640161799845143582721725435402373376582378959348895322341665958173895043125711494292565882931484677006517799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G022082P02AtanSeries.lo = N3.frac (14618371971464157127185743552536971790485433704081180768121710213567105088898969833694307773323812521854747178492206141370139557047186703611139279780248340044249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25e28e8808d7828a
  have hBridge52 : q11EdgeS002G022082P02AtanSeries.hi = N3.frac (14618371971605969455269695419298463450468397405274357640161799845143582721725435402373376582378959348895322341665958173895043125711494292565882931484677006517799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f793dc704a965a6b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (14618371971464157127185743552536971790485433704081180768121710213567105088898969833694307773323812521854747178492206141370139557047186703611139279780248340044249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14618371971464157127185743552536971790485433704081180768121710213567105088898969833694307773323812521854747178492206141370139557047186703611139279780248340044249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanH0) - ((q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanP6) / (13 : Rat))) = q11EdgeS002G022082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (14618371971605969455269695419298463450468397405274357640161799845143582721725435402373376582378959348895322341665958173895043125711494292565882931484677006517799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14618371971605969455269695419298463450468397405274357640161799845143582721725435402373376582378959348895322341665958173895043125711494292565882931484677006517799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanH0) + ((q11EdgeS002G022082P02AtanDown * q11EdgeS002G022082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G022082P02AtanUp - q11EdgeS002G022082P02AtanDown)) = q11EdgeS002G022082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e3fdf3cc9be36da4 : q11EdgeS002G022082P02AtanShifted.lo = N3.frac (14618371971464157127185743552536971790485433704081180768121710213567105088898969833694307773323812521854747178492206141370139557047186703611139279780248340044249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e529c4bf3f0b2c4 : q11EdgeS002G022082P02AtanShifted.hi = N3.frac (14618371971605969455269695419298463450468397405274357640161799845143582721725435402373376582378959348895322341665958173895043125711494292565882931484677006517799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P02AtanShifted_exact : atanS q11EdgeS002G022082P02AtanReduced = q11EdgeS002G022082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G022082P02AtanReduced q11EdgeS002G022082P02AtanRatio q11EdgeS002G022082P02AtanIndex q11EdgeS002G022082P02AtanSeries q11EdgeS002G022082P02AtanShifted
    q11EdgeS002G022082P02AtanIndex_exact q11EdgeS002G022082P02AtanRatio_exact q11EdgeS002G022082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P02AtanSeries.lo = N3.frac (14618371971464157127185743552536971790485433704081180768121710213567105088898969833694307773323812521854747178492206141370139557047186703611139279780248340044249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25e28e8808d7828a
  have hBridge5 : q11EdgeS002G022082P02AtanSeries.hi = N3.frac (14618371971605969455269695419298463450468397405274357640161799845143582721725435402373376582378959348895322341665958173895043125711494292565882931484677006517799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f793dc704a965a6b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14618371971464157127185743552536971790485433704081180768121710213567105088898969833694307773323812521854747178492206141370139557047186703611139279780248340044249 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14618371971464157127185743552536971790485433704081180768121710213567105088898969833694307773323812521854747178492206141370139557047186703611139279780248340044249 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G022082P02AtanSeries.lo) = N3.frac (14618371971464157127185743552536971790485433704081180768121710213567105088898969833694307773323812521854747178492206141370139557047186703611139279780248340044249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14618371971605969455269695419298463450468397405274357640161799845143582721725435402373376582378959348895322341665958173895043125711494292565882931484677006517799 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14618371971605969455269695419298463450468397405274357640161799845143582721725435402373376582378959348895322341665958173895043125711494292565882931484677006517799 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G022082P02AtanSeries.hi) = N3.frac (14618371971605969455269695419298463450468397405274357640161799845143582721725435402373376582378959348895322341665958173895043125711494292565882931484677006517799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G022082P02AtanShifted.lo = N3.frac (14618371971464157127185743552536971790485433704081180768121710213567105088898969833694307773323812521854747178492206141370139557047186703611139279780248340044249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3fdf3cc9be36da4
  have hBridge17 : q11EdgeS002G022082P02AtanShifted.hi = N3.frac (14618371971605969455269695419298463450468397405274357640161799845143582721725435402373376582378959348895322341665958173895043125711494292565882931484677006517799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e529c4bf3f0b2c4
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (14618371971464157127185743552536971790485433704081180768121710213567105088898969833694307773323812521854747178492206141370139557047186703611139279780248340044249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14618371971464157127185743552536971790485433704081180768121710213567105088898969833694307773323812521854747178492206141370139557047186703611139279780248340044249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G022082P02AtanSeries.lo) = q11EdgeS002G022082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (14618371971605969455269695419298463450468397405274357640161799845143582721725435402373376582378959348895322341665958173895043125711494292565882931484677006517799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14618371971605969455269695419298463450468397405274357640161799845143582721725435402373376582378959348895322341665958173895043125711494292565882931484677006517799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G022082P02AtanSeries.hi) = q11EdgeS002G022082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G022082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f786cda8dd48f013 : q11EdgeS002G022082P02AtanPositive.lo = N3.frac (4353451277752227226889870836258457509484557571749505626363288737575284563616530261964489733119480351368515282694040105616530646754980967029001417476230705836948193205462405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f852aa40509276d : q11EdgeS002G022082P02AtanPositive.hi = N3.frac (4353451277754932082405484657159621563334948254063991753562840203836459063380818202656945039950754677105709857254353141268639494364136254334460421908490203613454493039922343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P02AtanPositive_exact : atanP q11EdgeS002G022082P02AtanMagnitude = q11EdgeS002G022082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G022082P02AtanMagnitude q11EdgeS002G022082P02AtanReduced q11EdgeS002G022082P02AtanShifted q11EdgeS002G022082P02AtanPositive
    q11EdgeS002G022082P02AtanReduced_exact q11EdgeS002G022082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P02AtanMagnitude = N3.frac (9511823929590168864589) (902018187450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt7 : (1 : Int) * 902018187450000000000 < (9511823929590168864589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8609805742140168864588 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G022082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G022082P02AtanShifted.lo = N3.frac (14618371971464157127185743552536971790485433704081180768121710213567105088898969833694307773323812521854747178492206141370139557047186703611139279780248340044249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3fdf3cc9be36da4
  have hBridge24 : q11EdgeS002G022082P02AtanShifted.hi = N3.frac (14618371971605969455269695419298463450468397405274357640161799845143582721725435402373376582378959348895322341665958173895043125711494292565882931484677006517799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e529c4bf3f0b2c4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14618371971605969455269695419298463450468397405274357640161799845143582721725435402373376582378959348895322341665958173895043125711494292565882931484677006517799 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4353451277752227226889870836258457509484557571749505626363288737575284563616530261964489733119480351368515282694040105616530646754980967029001417476230705836948193205462405557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082P02AtanShifted.hi) = N3.frac (4353451277752227226889870836258457509484557571749505626363288737575284563616530261964489733119480351368515282694040105616530646754980967029001417476230705836948193205462405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14618371971464157127185743552536971790485433704081180768121710213567105088898969833694307773323812521854747178492206141370139557047186703611139279780248340044249 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4353451277754932082405484657159621563334948254063991753562840203836459063380818202656945039950754677105709857254353141268639494364136254334460421908490203613454493039922343499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082P02AtanShifted.lo) = N3.frac (4353451277754932082405484657159621563334948254063991753562840203836459063380818202656945039950754677105709857254353141268639494364136254334460421908490203613454493039922343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G022082P02AtanPositive.lo = N3.frac (4353451277752227226889870836258457509484557571749505626363288737575284563616530261964489733119480351368515282694040105616530646754980967029001417476230705836948193205462405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f786cda8dd48f013
  have hBridge46 : q11EdgeS002G022082P02AtanPositive.hi = N3.frac (4353451277754932082405484657159621563334948254063991753562840203836459063380818202656945039950754677105709857254353141268639494364136254334460421908490203613454493039922343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f852aa40509276d
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4353451277752227226889870836258457509484557571749505626363288737575284563616530261964489733119480351368515282694040105616530646754980967029001417476230705836948193205462405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4353451277752227226889870836258457509484557571749505626363288737575284563616530261964489733119480351368515282694040105616530646754980967029001417476230705836948193205462405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082P02AtanShifted.hi) = q11EdgeS002G022082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4353451277754932082405484657159621563334948254063991753562840203836459063380818202656945039950754677105709857254353141268639494364136254334460421908490203613454493039922343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4353451277754932082405484657159621563334948254063991753562840203836459063380818202656945039950754677105709857254353141268639494364136254334460421908490203613454493039922343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082P02AtanShifted.lo) = q11EdgeS002G022082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G022082P02AtanValue_exact : atanI q11EdgeS002G022082P02AtanArgument = q11EdgeS002G022082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G022082P02AtanArgument q11EdgeS002G022082P02AtanMagnitude q11EdgeS002G022082P02AtanPositive q11EdgeS002G022082P02AtanValue
    q11EdgeS002G022082P02AtanMagnitude_exact q11EdgeS002G022082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P02AtanArgument = N3.frac (9511823929590168864589) (902018187450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt7 : (0 : Int) * 902018187450000000000 ≤ (9511823929590168864589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9511823929590168864589 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G022082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082P02AtanPositive.lo = N3.frac (4353451277752227226889870836258457509484557571749505626363288737575284563616530261964489733119480351368515282694040105616530646754980967029001417476230705836948193205462405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f786cda8dd48f013
  have hBridge10 : q11EdgeS002G022082P02AtanPositive.hi = N3.frac (4353451277754932082405484657159621563334948254063991753562840203836459063380818202656945039950754677105709857254353141268639494364136254334460421908490203613454493039922343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f852aa40509276d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1623151644148 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4353451277752227226889870836258457509484557571749505626363288737575284563616530261964489733119480351368515282694040105616530646754980967029001417476230705836948193205462405557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1708252382329426755182498337495204189186097171950941135141167887883285437843408730327485930210647415944761146040191847207674256932260792822268217986214672320112748749737951232 rfl
  have hInt13 : (4353451277752227226889870836258457509484557571749505626363288737575284563616530261964489733119480351368515282694040105616530646754980967029001417476230705836948193205462405557 : Int) * 1099511627776 < ((1623151644148 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1240745216324207455512384260376779887045875647329255933704329305634521499337562576166852095965759639232472667690327020764529569489927357779475452519054166079887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G022082P02AtanPositive.lo) = N3.frac (1623151644148) 1099511627776 := root129_rdn_cert (1623151644148 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1623151644150 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4353451277754932082405484657159621563334948254063991753562840203836459063380818202656945039950754677105709857254353141268639494364136254334460421908490203613454493039922343499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1733274874547236547329435801885199598098061214819765112207189679780240484990920440017114379733898223213112650271793661109326216092251536370563673363640215225878453218101428223 rfl
  have hInt17 : (4353451277754932082405484657159621563334948254063991753562840203836459063380818202656945039950754677105709857254353141268639494364136254334460421908490203613454493039922343499 : Int) * 1099511627776 ≤ (1623151644150 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1215722724106397663365446795986784478133911604460431956638307513737566452190050866477223646442508831964121163458725206862877610329936614231179997141628623174121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G022082P02AtanPositive.hi) = N3.frac (1623151644150) 1099511627776 := root129_rup_cert (1623151644150 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G022082P02AtanValue.lo = N3.frac (405787911037) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G022082P02AtanValue.hi = N3.frac (811575822075) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1623151644148 : Int) * 274877906944 = (405787911037 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G022082P02AtanPositive.lo) = q11EdgeS002G022082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1623151644150 : Int) * 549755813888 = (811575822075 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G022082P02AtanPositive.hi) = q11EdgeS002G022082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G022082P02 : EV := ⟨⟨((-227228787079 : Rat) / 549755813888), ((-227228787077 : Rat) / 549755813888)⟩, ⟨((1410425342935 : Rat) / 2199023255552), ((1410425342937 : Rat) / 2199023255552)⟩, ⟨((405787911037 : Rat) / 274877906944), ((811575822075 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G022082P02AtU_exact : edge q11EdgeS002G022082P02U q11EdgeS002G022082Y = q11EdgeS002G022082P02 := by
  refine q11Edge082_exact q11EdgeS002G022082P02U q11EdgeS002G022082Y q11EdgeS002G022082P02LogArgument q11EdgeS002G022082P02AtanArgument q11EdgeS002G022082P02LogValue q11EdgeS002G022082P02AtanValue q11EdgeS002G022082P02
    q11EdgeS002G022082P02LogArgument_exact q11EdgeS002G022082P02AtanArgument_exact q11EdgeS002G022082P02LogValue_exact q11EdgeS002G022082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P02U = N3.frac (9511823929590168864589) (5031030560458060805000) := rfl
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
  have hInt18 : (0 : Int) * 5031030560458060805000 ≤ (9511823929590168864589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9511823929590168864589 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G022082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006206112091612161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006206112091612160 rfl
  have hInt22 : (0 : Int) * 1006206112091612161 ≤ (180403637490000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180403637490000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G022082P02LogValue.lo = N3.frac (1410425342935) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G022082P02LogValue.hi = N3.frac (1410425342937) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1410425342935 : Int) * (2199023255552 : Int) = (1410425342935 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P02LogValue.lo) = N3.frac (1410425342935) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1410425342937 : Int) * (2199023255552 : Int) = (1410425342937 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P02LogValue.hi) = N3.frac (1410425342937) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G022082P02AtanValue.lo = N3.frac (405787911037) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G022082P02AtanValue.hi = N3.frac (811575822075) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1410425342935 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-788597912617 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P02LogValue.lo) - (1 : Rat)) = N3.frac (-788597912617) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9511823929590168864589 : Int) * (-788597912617 : Int) * (11063353201840088031771869839360000 : Int) = (-7501004496055237546899430327619413 : Int) * 5031030560458060805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7501004496055237546899430327619413) (11063353201840088031771869839360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2160811172234392193705443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (180403637490000000 : Int) * (405787911037 : Int) * (2160811172234392193705443328 : Int) = (571918868754244671696328125 : Int) * 1006206112091612161 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G022082Y * q11EdgeS002G022082P02AtanValue.lo) = N3.frac (571918868754244671696328125) (2160811172234392193705443328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2160811172234392193705443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7501004496055237546899430327619413 : Int) * 2160811172234392193705443328 + (571918868754244671696328125 : Int) * 11063353201840088031771869839360000) * (11063353201840088031771869839360000 : Int) = (-4572779888033504827814230327619413 : Int) * 11063353201840088031771869839360000 * 2160811172234392193705443328 := rfl
  have hBridge57 : ((q11EdgeS002G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P02AtanValue.lo)) = N3.frac (-4572779888033504827814230327619413) (11063353201840088031771869839360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1410425342937 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-788597912615 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P02LogValue.hi) - (1 : Rat)) = N3.frac (-788597912615) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2212670640368017606354373967872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9511823929590168864589 : Int) * (-788597912615 : Int) * (2212670640368017606354373967872000 : Int) = (-1500200899207242779808049997978047 : Int) * 5031030560458060805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1500200899207242779808049997978047) (2212670640368017606354373967872000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4321622344468784387410886656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (180403637490000000 : Int) * (811575822075 : Int) * (4321622344468784387410886656 : Int) = (1143837737509898746810546875 : Int) * 1006206112091612161 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G022082Y * q11EdgeS002G022082P02AtanValue.hi) = N3.frac (1143837737509898746810546875) (4321622344468784387410886656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2212670640368017606354373967872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4321622344468784387410886656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2212670640368017606354373967872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1500200899207242779808049997978047 : Int) * 4321622344468784387410886656 + (1143837737509898746810546875 : Int) * 2212670640368017606354373967872000) * (2212670640368017606354373967872000 : Int) = (-914555977602174621441049997978047 : Int) * 2212670640368017606354373967872000 * 4321622344468784387410886656 := rfl
  have hBridge77 : ((q11EdgeS002G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P02AtanValue.hi)) = N3.frac (-914555977602174621441049997978047) (2212670640368017606354373967872000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11063353201840088031771869839360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-454457574158 : Int) * 11063353201840088031771869839360000 ≤ (-4572779888033504827814230327619413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8314631899833810001864188611264512 rfl
  have hInt80 : (-4572779888033504827814230327619413 : Int) * 1099511627776 < ((-454457574158 : Int)+1) * 11063353201840088031771869839360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2748721302006278029907681228095487 rfl
  have hBridge81 : (rdn ((q11EdgeS002G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P02AtanValue.lo))) = N3.frac (-454457574158) 1099511627776 := root129_rdn_cert (-454457574158 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2212670640368017606354373967872000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-454457574154 : Int)-1) * 2212670640368017606354373967872000 < (-914555977602174621441049997978047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1682452093032609347061864726527 rfl
  have hInt84 : (-914555977602174621441049997978047 : Int) * 1099511627776 ≤ (-454457574154 : Int) * 2212670640368017606354373967872000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2210988188274984997007312103145472 rfl
  have hBridge85 : (rup ((q11EdgeS002G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P02AtanValue.hi))) = N3.frac (-454457574154) 1099511627776 := root129_rup_cert (-454457574154 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G022082P02.g.lo = N3.frac (-227228787079) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-454457574158 : Int) * 549755813888 = (-227228787079 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P02AtanValue.lo))) = q11EdgeS002G022082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G022082P02.g.hi = N3.frac (-227228787077) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-454457574154 : Int) * 549755813888 = (-227228787077 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P02AtanValue.hi))) = q11EdgeS002G022082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G022082P02.l.lo = N3.frac (1410425342935) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1410425342935 : Int) * 2199023255552 = (1410425342935 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P02LogValue.lo) = q11EdgeS002G022082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G022082P02.l.hi = N3.frac (1410425342937) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1410425342937 : Int) * 2199023255552 = (1410425342937 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P02LogValue.hi) = q11EdgeS002G022082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G022082P02.a.lo = N3.frac (405787911037) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (405787911037 : Int) * 274877906944 = (405787911037 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G022082P02AtanValue.lo = q11EdgeS002G022082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G022082P02.a.hi = N3.frac (811575822075) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (811575822075 : Int) * 549755813888 = (811575822075 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G022082P02AtanValue.hi = q11EdgeS002G022082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G022082P02_exact : edge (q11EdgeS002G022082X - pinnedEdge 2) q11EdgeS002G022082Y = q11EdgeS002G022082P02 := by
  rw [q11EdgeS002G022082P02U_exact]
  exact q11EdgeS002G022082P02AtU_exact

end Li2Lean.P0.Q11Data
end
