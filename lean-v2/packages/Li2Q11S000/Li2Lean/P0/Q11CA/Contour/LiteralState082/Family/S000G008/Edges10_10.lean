/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G008.Coordinates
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
def q11EdgeS000G008082F01U : Rat := ((19532286859655810387629 : Rat) / 5000212520118395605000)
def q11EdgeS000G008082F01LogArgument : Rat := ((381515802351647431074895812999144099236241641 : Rat) / 25002125246348756772881966719283316025000000)
def q11EdgeS000G008082F01AtanArgument : Rat := ((19532286859655810387629 : Rat) / 74648400950000000000)
theorem q11EdgeS000G008082F01U_exact : q11EdgeS000G008082X + frequencyEdge 1 = q11EdgeS000G008082F01U := by
  have hBridge1 : q11EdgeS000G008082X = N3.frac (12031968079478216980129) (5000212520118395605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031968079478216980129 : Int) * 2 + (3 : Int) * 5000212520118395605000) * (5000212520118395605000 : Int) = (19532286859655810387629 : Int) * 5000212520118395605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G008082X + frequencyEdge 1) = N3.frac (19532286859655810387629) (5000212520118395605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G008082F01U = N3.frac (19532286859655810387629) (5000212520118395605000) := rfl
  have hInt9 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19532286859655810387629 : Int) * 5000212520118395605000 = (19532286859655810387629 : Int) * 5000212520118395605000 := rfl
  have hBridge12 : (q11EdgeS000G008082X + frequencyEdge 1) = q11EdgeS000G008082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G008082F01LogArgument_exact : q11EdgeS000G008082F01U ^ 2 + q11EdgeS000G008082Y ^ 2 = q11EdgeS000G008082F01LogArgument := by
  have hBridge1 : q11EdgeS000G008082F01U = N3.frac (19532286859655810387629) (5000212520118395605000) := rfl
  have hInt2 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19532286859655810387629 : Int) * (19532286859655810387629 : Int) * (25002125246348756772881966719283316025000000 : Int) = (381510229967883039113993312999144099236241641 : Int) * 5000212520118395605000 * 5000212520118395605000 := rfl
  have hBridge6 : (q11EdgeS000G008082F01U * q11EdgeS000G008082F01U) = N3.frac (381510229967883039113993312999144099236241641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F01U ^ 2) = (q11EdgeS000G008082F01U * q11EdgeS000G008082F01U) := pow_two q11EdgeS000G008082F01U
  have hBridge8 : (q11EdgeS000G008082F01U ^ 2) = N3.frac (381510229967883039113993312999144099236241641) (25002125246348756772881966719283316025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt10 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000085009853950270915278668771332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14929680190000000 : Int) * (14929680190000000 : Int) * (1000085009853950270915278668771332641 : Int) = (222895350575678436100000000000000 : Int) * 1000042504023679121 * 1000042504023679121 := rfl
  have hBridge14 : (q11EdgeS000G008082Y * q11EdgeS000G008082Y) = N3.frac (222895350575678436100000000000000) (1000085009853950270915278668771332641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G008082Y ^ 2) = (q11EdgeS000G008082Y * q11EdgeS000G008082Y) := pow_two q11EdgeS000G008082Y
  have hBridge16 : (q11EdgeS000G008082Y ^ 2) = N3.frac (222895350575678436100000000000000) (1000085009853950270915278668771332641) := hBridge15.trans hBridge14
  have hInt17 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000085009853950270915278668771332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((381510229967883039113993312999144099236241641 : Int) * 1000085009853950270915278668771332641 + (222895350575678436100000000000000 : Int) * 25002125246348756772881966719283316025000000) * (25002125246348756772881966719283316025000000 : Int) = (381515802351647431074895812999144099236241641 : Int) * 25002125246348756772881966719283316025000000 * 1000085009853950270915278668771332641 := rfl
  have hBridge21 : ((q11EdgeS000G008082F01U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = N3.frac (381515802351647431074895812999144099236241641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G008082F01LogArgument = N3.frac (381515802351647431074895812999144099236241641) (25002125246348756772881966719283316025000000) := rfl
  have hInt23 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381515802351647431074895812999144099236241641 : Int) * 25002125246348756772881966719283316025000000 = (381515802351647431074895812999144099236241641 : Int) * 25002125246348756772881966719283316025000000 := rfl
  have hBridge26 : ((q11EdgeS000G008082F01U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = q11EdgeS000G008082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G008082F01AtanArgument_exact : q11EdgeS000G008082F01U / q11EdgeS000G008082Y = q11EdgeS000G008082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G008082F01U = N3.frac (19532286859655810387629) (5000212520118395605000) := rfl
  have hBridge2 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14929680190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19532286859655810387629 : Int) * 1000042504023679121 * (74648400950000000000 : Int) = (19532286859655810387629 : Int) * 5000212520118395605000 * (14929680190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G008082F01U / q11EdgeS000G008082Y) = N3.frac (19532286859655810387629) (74648400950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G008082F01AtanArgument = N3.frac (19532286859655810387629) (74648400950000000000) := rfl
  have hInt10 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19532286859655810387629 : Int) * 74648400950000000000 = (19532286859655810387629 : Int) * 74648400950000000000 := rfl
  have hBridge13 : (q11EdgeS000G008082F01U / q11EdgeS000G008082Y) = q11EdgeS000G008082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G008082F01LogK : Int := 4
def q11EdgeS000G008082F01LogDown : Rat := ((1048613509683 : Rat) / 1099511627776)
def q11EdgeS000G008082F01LogUp : Rat := ((262153377421 : Rat) / 274877906944)
def q11EdgeS000G008082F01LogY : Rat := ((-50898118093 : Rat) / 2148125137459)
theorem q11EdgeS000G008082F01LogK_exact : logRed q11EdgeS000G008082F01LogArgument = q11EdgeS000G008082F01LogK := by
  have hBridge1 : q11EdgeS000G008082F01LogArgument = N3.frac (381515802351647431074895812999144099236241641) (25002125246348756772881966719283316025000000) := rfl
  have hInt2 : (25002125246348756772881966719283316025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7554492309931374709412245575647118612463961 : Int) * 381515802351647431074895812999144099236241641 + (-115276528158490104507044720490762567760405608 : Int) * 25002125246348756772881966719283316025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G008082F01LogArgument.num = (381515802351647431074895812999144099236241641 : Int) ∧ q11EdgeS000G008082F01LogArgument.den = (25002125246348756772881966719283316025000000 : Nat) := N3.canonical hInt2 (7554492309931374709412245575647118612463961) (-115276528158490104507044720490762567760405608) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 381515802351647431074895812999144099236241641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (381515802351647431074895812999144099236241641 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 381515802351647431074895812999144099236241641 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25002125246348756772881966719283316025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25002125246348756772881966719283316025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25002125246348756772881966719283316025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400034003941580108366111467508533056400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (381515802351647431074895812999144099236241641 : Int) * 1 * (400034003941580108366111467508533056400000000 : Int) = (381515802351647431074895812999144099236241641 : Int) * 25002125246348756772881966719283316025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G008082F01LogArgument / pow2z (4 : Int)) = N3.frac (381515802351647431074895812999144099236241641) (400034003941580108366111467508533056400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (400034003941580108366111467508533056400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400034003941580108366111467508533056399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (381515802351647431074895812999144099236241641 : Int) * 3 ≤ (4 : Int) * 400034003941580108366111467508533056400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 455588608711378140239758431036699927891275077 rfl
  have hBridge42 : (q11EdgeS000G008082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (400034003941580108366111467508533056400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400034003941580108366111467508533056399999999 rfl
  have hInt45 : (2 : Int) * 400034003941580108366111467508533056400000000 ≤ (381515802351647431074895812999144099236241641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344479399171782076492464503980366184908724923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G008082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G008082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G008082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 381515802351647431074895812999144099236241641 : Int) - (Nat.log2 25002125246348756772881966719283316025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G008082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G008082F01LogDown_exact : rdn (q11EdgeS000G008082F01LogArgument / pow2z q11EdgeS000G008082F01LogK) = q11EdgeS000G008082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G008082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G008082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F01LogArgument = N3.frac (381515802351647431074895812999144099236241641) (25002125246348756772881966719283316025000000) := rfl
  have hInt10 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400034003941580108366111467508533056400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381515802351647431074895812999144099236241641 : Int) * 1 * (400034003941580108366111467508533056400000000 : Int) = (381515802351647431074895812999144099236241641 : Int) * 25002125246348756772881966719283316025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F01LogArgument / pow2z q11EdgeS000G008082F01LogK) = N3.frac (381515802351647431074895812999144099236241641) (400034003941580108366111467508533056400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400034003941580108366111467508533056400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048613509683 : Int) * 400034003941580108366111467508533056400000000 ≤ (381515802351647431074895812999144099236241641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203182565919844076979361023598339947183420416 rfl
  have hInt18 : (381515802351647431074895812999144099236241641 : Int) * 1099511627776 < ((1048613509683 : Int)+1) * 400034003941580108366111467508533056400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196851438021736031386750443910193109216579583 rfl
  have hBridge19 : (rdn (q11EdgeS000G008082F01LogArgument / pow2z q11EdgeS000G008082F01LogK)) = N3.frac (1048613509683) 1099511627776 := root129_rdn_cert (1048613509683 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082F01LogDown = N3.frac (1048613509683) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048613509683 : Int) * 1099511627776 = (1048613509683 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G008082F01LogArgument / pow2z q11EdgeS000G008082F01LogK)) = q11EdgeS000G008082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082F01LogUp_exact : rup (q11EdgeS000G008082F01LogArgument / pow2z q11EdgeS000G008082F01LogK) = q11EdgeS000G008082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G008082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G008082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F01LogArgument = N3.frac (381515802351647431074895812999144099236241641) (25002125246348756772881966719283316025000000) := rfl
  have hInt10 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400034003941580108366111467508533056400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381515802351647431074895812999144099236241641 : Int) * 1 * (400034003941580108366111467508533056400000000 : Int) = (381515802351647431074895812999144099236241641 : Int) * 25002125246348756772881966719283316025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F01LogArgument / pow2z q11EdgeS000G008082F01LogK) = N3.frac (381515802351647431074895812999144099236241641) (400034003941580108366111467508533056400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400034003941580108366111467508533056400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048613509684 : Int)-1) * 400034003941580108366111467508533056400000000 < (381515802351647431074895812999144099236241641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203182565919844076979361023598339947183420415 rfl
  have hInt18 : (381515802351647431074895812999144099236241641 : Int) * 1099511627776 ≤ (1048613509684 : Int) * 400034003941580108366111467508533056400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196851438021736031386750443910193109216579584 rfl
  have hBridge19 : (rup (q11EdgeS000G008082F01LogArgument / pow2z q11EdgeS000G008082F01LogK)) = N3.frac (1048613509684) 1099511627776 := root129_rup_cert (1048613509684 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082F01LogUp = N3.frac (262153377421) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048613509684 : Int) * 274877906944 = (262153377421 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G008082F01LogArgument / pow2z q11EdgeS000G008082F01LogK)) = q11EdgeS000G008082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082F01LogY_exact : logCoordinate q11EdgeS000G008082F01LogDown = q11EdgeS000G008082F01LogY := by
  have hBridge1 : q11EdgeS000G008082F01LogDown = N3.frac (1048613509683) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1048613509683 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-50898118093 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G008082F01LogDown - (1 : Rat)) = N3.frac (-50898118093) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1048613509683 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2148125137459 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G008082F01LogDown + (1 : Rat)) = N3.frac (2148125137459) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50898118093 : Int) * 1099511627776 * (2148125137459 : Int) = (-50898118093 : Int) * 1099511627776 * (2148125137459 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G008082F01LogDown - (1 : Rat)) / (q11EdgeS000G008082F01LogDown + (1 : Rat))) = N3.frac (-50898118093) (2148125137459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G008082F01LogDown = ((q11EdgeS000G008082F01LogDown - (1 : Rat)) / (q11EdgeS000G008082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G008082F01LogDown = N3.frac (-50898118093) (2148125137459) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G008082F01LogY = N3.frac (-50898118093) (2148125137459) := rfl
  have hInt23 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50898118093 : Int) * 2148125137459 = (-50898118093 : Int) * 2148125137459 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G008082F01LogDown = q11EdgeS000G008082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G008082F01LogH0 : Rat := ((1035815163929659964296401565280832851401356474705980322324789044881773644675483668104751925664831964841062220649983061776394964 : Rat) / 1035621294051108618997297510992644581111110194611844696765247935457597245241138072631494038992685819123246802340315511788563495)
def q11EdgeS000G008082F01LogH1 : Rat := ((74835366200539387923075878189741996408742034751745418060139459593933667526792085704942373611434622181 : Rat) / 224430469043838251159354305591012749088352372624759368088878488137673677889253474463554015875408914895)
def q11EdgeS000G008082F01LogH2 : Rat := ((9731210256996605638409456406576109832735850925006959541983349099624800436384 : Rat) / 48636538978650523187853739066530038206790519767799050200841898677522874474295)
def q11EdgeS000G008082F01LogH3 : Rat := ((301276423283751622690749543192964925793067382675945 : Rat) / 2108014062350628004689343304065118300411970343800339)
def q11EdgeS000G008082F01LogH4 : Rat := ((50782173233844404860353332 : Rat) / 456829719012141516852691419)
def q11EdgeS000G008082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082F01LogP1 : Rat := ((2590618425408973956649 : Rat) / 4614441606183247644976681)
def q11EdgeS000G008082F01LogP2 : Rat := ((6711303826068471560047361012867138131309201 : Rat) / 21293071336875030350397407111768871721333033775761)
def q11EdgeS000G008082F01LogP3 : Rat := ((17386427350330726215067982236464768943252863163939169039388827449 : Rat) / 98255634300304087248189371851575834761192969227876869092609896318228029241)
def q11EdgeS000G008082F01LogP4 : Rat := ((45041599045801305161840773768252238105522491227318304893284233827313237115582267258401 : Rat) / 453394886957248992241119809274773230481519944696483571896724218459946824018693887805159628031129121)
def q11EdgeS000G008082F01LogP5 : Rat := ((116685596397936121016871498183017216623791467224856845211005554144996131134548059351139866610555422655058249 : Rat) / 2092164230406280038378378810086150668911333726488575144980298859510297465133612267942412199985223877016660206748112145027401)
def q11EdgeS000G008082F01LogP6 : Rat := ((302287856008328317122149276760103645373315433770016894849838709093918787629470226597949860404627332289777255298379489807095847601 : Rat) / 9654169671755093060906868984644809582660433014180683104394335231193851662144527072895770299467914970120716213352667817031998343857016466610751036081)
theorem q11EdgeS000G008082F01LogH6_exact : hsum (q11EdgeS000G008082F01LogY ^ 2) 6 0 = q11EdgeS000G008082F01LogH6 := by
  have hBridge1 : q11EdgeS000G008082F01LogY = N3.frac (-50898118093) (2148125137459) := rfl
  have hInt2 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50898118093 : Int) * (-50898118093 : Int) * (4614441606183247644976681 : Int) = (2590618425408973956649 : Int) * 2148125137459 * 2148125137459 := rfl
  have hBridge6 : (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) = N3.frac (2590618425408973956649) (4614441606183247644976681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F01LogY ^ 2) = (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) := pow_two q11EdgeS000G008082F01LogY
  have hBridge8 : (q11EdgeS000G008082F01LogY ^ 2) = N3.frac (2590618425408973956649) (4614441606183247644976681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G008082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G008082F01LogH5_exact : hsum (q11EdgeS000G008082F01LogY ^ 2) 5 1 = q11EdgeS000G008082F01LogH5 := by
  have hBridge1 : q11EdgeS000G008082F01LogY = N3.frac (-50898118093) (2148125137459) := rfl
  have hInt2 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50898118093 : Int) * (-50898118093 : Int) * (4614441606183247644976681 : Int) = (2590618425408973956649 : Int) * 2148125137459 * 2148125137459 := rfl
  have hBridge6 : (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) = N3.frac (2590618425408973956649) (4614441606183247644976681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F01LogY ^ 2) = (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) := pow_two q11EdgeS000G008082F01LogY
  have hBridge8 : (q11EdgeS000G008082F01LogY ^ 2) = N3.frac (2590618425408973956649) (4614441606183247644976681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2590618425408973956649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4614441606183247644976681 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G008082F01LogY ^ 2) * q11EdgeS000G008082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082F01LogY ^ 2) * q11EdgeS000G008082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082F01LogY ^ 2) * q11EdgeS000G008082F01LogH6)) = q11EdgeS000G008082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F01LogY ^ 2) 5 0 q11EdgeS000G008082F01LogH6 q11EdgeS000G008082F01LogH5 q11EdgeS000G008082F01LogH6_exact hBridge32
theorem q11EdgeS000G008082F01LogH4_exact : hsum (q11EdgeS000G008082F01LogY ^ 2) 4 2 = q11EdgeS000G008082F01LogH4 := by
  have hBridge1 : q11EdgeS000G008082F01LogY = N3.frac (-50898118093) (2148125137459) := rfl
  have hInt2 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50898118093 : Int) * (-50898118093 : Int) * (4614441606183247644976681 : Int) = (2590618425408973956649 : Int) * 2148125137459 * 2148125137459 := rfl
  have hBridge6 : (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) = N3.frac (2590618425408973956649) (4614441606183247644976681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F01LogY ^ 2) = (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) := pow_two q11EdgeS000G008082F01LogY
  have hBridge8 : (q11EdgeS000G008082F01LogY ^ 2) = N3.frac (2590618425408973956649) (4614441606183247644976681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F01LogH4 = N3.frac (50782173233844404860353332) (456829719012141516852691419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50758857668015724094743491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2590618425408973956649 : Int) * (1 : Int) * (50758857668015724094743491 : Int) = (2590618425408973956649 : Int) * 4614441606183247644976681 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G008082F01LogY ^ 2) * q11EdgeS000G008082F01LogH5) = N3.frac (2590618425408973956649) (50758857668015724094743491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50758857668015724094743491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (456829719012141516852691419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50758857668015724094743491 + (2590618425408973956649 : Int) * 9) * (456829719012141516852691419 : Int) = (50782173233844404860353332 : Int) * 9 * 50758857668015724094743491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082F01LogY ^ 2) * q11EdgeS000G008082F01LogH5)) = N3.frac (50782173233844404860353332) (456829719012141516852691419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (456829719012141516852691419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (456829719012141516852691419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50782173233844404860353332 : Int) * 456829719012141516852691419 = (50782173233844404860353332 : Int) * 456829719012141516852691419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082F01LogY ^ 2) * q11EdgeS000G008082F01LogH5)) = q11EdgeS000G008082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F01LogY ^ 2) 4 1 q11EdgeS000G008082F01LogH5 q11EdgeS000G008082F01LogH4 q11EdgeS000G008082F01LogH5_exact hBridge32
theorem q11EdgeS000G008082F01LogH3_exact : hsum (q11EdgeS000G008082F01LogY ^ 2) 3 3 = q11EdgeS000G008082F01LogH3 := by
  have hBridge1 : q11EdgeS000G008082F01LogY = N3.frac (-50898118093) (2148125137459) := rfl
  have hInt2 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50898118093 : Int) * (-50898118093 : Int) * (4614441606183247644976681 : Int) = (2590618425408973956649 : Int) * 2148125137459 * 2148125137459 := rfl
  have hBridge6 : (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) = N3.frac (2590618425408973956649) (4614441606183247644976681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F01LogY ^ 2) = (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) := pow_two q11EdgeS000G008082F01LogY
  have hBridge8 : (q11EdgeS000G008082F01LogY ^ 2) = N3.frac (2590618425408973956649) (4614441606183247644976681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F01LogH3 = N3.frac (301276423283751622690749543192964925793067382675945) (2108014062350628004689343304065118300411970343800339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F01LogH4 = N3.frac (50782173233844404860353332) (456829719012141516852691419) := rfl
  have hInt19 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (456829719012141516852691419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2108014062350628004689343304065118300411970343800339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2590618425408973956649 : Int) * (50782173233844404860353332 : Int) * (2108014062350628004689343304065118300411970343800339 : Int) = (131557233661907735129071183662311448500190704468 : Int) * 4614441606183247644976681 * 456829719012141516852691419 := rfl
  have hBridge23 : ((q11EdgeS000G008082F01LogY ^ 2) * q11EdgeS000G008082F01LogH4) = N3.frac (131557233661907735129071183662311448500190704468) (2108014062350628004689343304065118300411970343800339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2108014062350628004689343304065118300411970343800339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2108014062350628004689343304065118300411970343800339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2108014062350628004689343304065118300411970343800339 + (131557233661907735129071183662311448500190704468 : Int) * 7) * (2108014062350628004689343304065118300411970343800339 : Int) = (301276423283751622690749543192964925793067382675945 : Int) * 7 * 2108014062350628004689343304065118300411970343800339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082F01LogY ^ 2) * q11EdgeS000G008082F01LogH4)) = N3.frac (301276423283751622690749543192964925793067382675945) (2108014062350628004689343304065118300411970343800339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2108014062350628004689343304065118300411970343800339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2108014062350628004689343304065118300411970343800339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (301276423283751622690749543192964925793067382675945 : Int) * 2108014062350628004689343304065118300411970343800339 = (301276423283751622690749543192964925793067382675945 : Int) * 2108014062350628004689343304065118300411970343800339 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082F01LogY ^ 2) * q11EdgeS000G008082F01LogH4)) = q11EdgeS000G008082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F01LogY ^ 2) 3 2 q11EdgeS000G008082F01LogH4 q11EdgeS000G008082F01LogH3 q11EdgeS000G008082F01LogH4_exact hBridge32
theorem q11EdgeS000G008082F01LogH2_exact : hsum (q11EdgeS000G008082F01LogY ^ 2) 2 4 = q11EdgeS000G008082F01LogH2 := by
  have hBridge1 : q11EdgeS000G008082F01LogY = N3.frac (-50898118093) (2148125137459) := rfl
  have hInt2 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50898118093 : Int) * (-50898118093 : Int) * (4614441606183247644976681 : Int) = (2590618425408973956649 : Int) * 2148125137459 * 2148125137459 := rfl
  have hBridge6 : (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) = N3.frac (2590618425408973956649) (4614441606183247644976681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F01LogY ^ 2) = (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) := pow_two q11EdgeS000G008082F01LogY
  have hBridge8 : (q11EdgeS000G008082F01LogY ^ 2) = N3.frac (2590618425408973956649) (4614441606183247644976681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F01LogH2 = N3.frac (9731210256996605638409456406576109832735850925006959541983349099624800436384) (48636538978650523187853739066530038206790519767799050200841898677522874474295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F01LogH3 = N3.frac (301276423283751622690749543192964925793067382675945) (2108014062350628004689343304065118300411970343800339) := rfl
  have hInt19 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2108014062350628004689343304065118300411970343800339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9727307795730104637570747813306007641358103953559810040168379735504574894859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2590618425408973956649 : Int) * (301276423283751622690749543192964925793067382675945 : Int) * (9727307795730104637570747813306007641358103953559810040168379735504574894859 : Int) = (780492253300200167741718654020438275549394289429900362993872824045108305 : Int) * 4614441606183247644976681 * 2108014062350628004689343304065118300411970343800339 := rfl
  have hBridge23 : ((q11EdgeS000G008082F01LogY ^ 2) * q11EdgeS000G008082F01LogH3) = N3.frac (780492253300200167741718654020438275549394289429900362993872824045108305) (9727307795730104637570747813306007641358103953559810040168379735504574894859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9727307795730104637570747813306007641358103953559810040168379735504574894859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48636538978650523187853739066530038206790519767799050200841898677522874474295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9727307795730104637570747813306007641358103953559810040168379735504574894859 + (780492253300200167741718654020438275549394289429900362993872824045108305 : Int) * 5) * (48636538978650523187853739066530038206790519767799050200841898677522874474295 : Int) = (9731210256996605638409456406576109832735850925006959541983349099624800436384 : Int) * 5 * 9727307795730104637570747813306007641358103953559810040168379735504574894859 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082F01LogY ^ 2) * q11EdgeS000G008082F01LogH3)) = N3.frac (9731210256996605638409456406576109832735850925006959541983349099624800436384) (48636538978650523187853739066530038206790519767799050200841898677522874474295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48636538978650523187853739066530038206790519767799050200841898677522874474295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48636538978650523187853739066530038206790519767799050200841898677522874474295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9731210256996605638409456406576109832735850925006959541983349099624800436384 : Int) * 48636538978650523187853739066530038206790519767799050200841898677522874474295 = (9731210256996605638409456406576109832735850925006959541983349099624800436384 : Int) * 48636538978650523187853739066530038206790519767799050200841898677522874474295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082F01LogY ^ 2) * q11EdgeS000G008082F01LogH3)) = q11EdgeS000G008082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F01LogY ^ 2) 2 3 q11EdgeS000G008082F01LogH3 q11EdgeS000G008082F01LogH2 q11EdgeS000G008082F01LogH3_exact hBridge32
theorem q11EdgeS000G008082F01LogH1_exact : hsum (q11EdgeS000G008082F01LogY ^ 2) 1 5 = q11EdgeS000G008082F01LogH1 := by
  have hBridge1 : q11EdgeS000G008082F01LogY = N3.frac (-50898118093) (2148125137459) := rfl
  have hInt2 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50898118093 : Int) * (-50898118093 : Int) * (4614441606183247644976681 : Int) = (2590618425408973956649 : Int) * 2148125137459 * 2148125137459 := rfl
  have hBridge6 : (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) = N3.frac (2590618425408973956649) (4614441606183247644976681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F01LogY ^ 2) = (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) := pow_two q11EdgeS000G008082F01LogY
  have hBridge8 : (q11EdgeS000G008082F01LogY ^ 2) = N3.frac (2590618425408973956649) (4614441606183247644976681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F01LogH1 = N3.frac (74835366200539387923075878189741996408742034751745418060139459593933667526792085704942373611434622181) (224430469043838251159354305591012749088352372624759368088878488137673677889253474463554015875408914895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F01LogH2 = N3.frac (9731210256996605638409456406576109832735850925006959541983349099624800436384) (48636538978650523187853739066530038206790519767799050200841898677522874474295) := rfl
  have hInt19 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48636538978650523187853739066530038206790519767799050200841898677522874474295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (224430469043838251159354305591012749088352372624759368088878488137673677889253474463554015875408914895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2590618425408973956649 : Int) * (9731210256996605638409456406576109832735850925006959541983349099624800436384 : Int) * (224430469043838251159354305591012749088352372624759368088878488137673677889253474463554015875408914895 : Int) = (25209852593304203291109659404413379291243876825628697179963548042441563707594217091034986298317216 : Int) * 4614441606183247644976681 * 48636538978650523187853739066530038206790519767799050200841898677522874474295 := rfl
  have hBridge23 : ((q11EdgeS000G008082F01LogY ^ 2) * q11EdgeS000G008082F01LogH2) = N3.frac (25209852593304203291109659404413379291243876825628697179963548042441563707594217091034986298317216) (224430469043838251159354305591012749088352372624759368088878488137673677889253474463554015875408914895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (224430469043838251159354305591012749088352372624759368088878488137673677889253474463554015875408914895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (224430469043838251159354305591012749088352372624759368088878488137673677889253474463554015875408914895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 224430469043838251159354305591012749088352372624759368088878488137673677889253474463554015875408914895 + (25209852593304203291109659404413379291243876825628697179963548042441563707594217091034986298317216 : Int) * 3) * (224430469043838251159354305591012749088352372624759368088878488137673677889253474463554015875408914895 : Int) = (74835366200539387923075878189741996408742034751745418060139459593933667526792085704942373611434622181 : Int) * 3 * 224430469043838251159354305591012749088352372624759368088878488137673677889253474463554015875408914895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082F01LogY ^ 2) * q11EdgeS000G008082F01LogH2)) = N3.frac (74835366200539387923075878189741996408742034751745418060139459593933667526792085704942373611434622181) (224430469043838251159354305591012749088352372624759368088878488137673677889253474463554015875408914895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (224430469043838251159354305591012749088352372624759368088878488137673677889253474463554015875408914895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (224430469043838251159354305591012749088352372624759368088878488137673677889253474463554015875408914895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74835366200539387923075878189741996408742034751745418060139459593933667526792085704942373611434622181 : Int) * 224430469043838251159354305591012749088352372624759368088878488137673677889253474463554015875408914895 = (74835366200539387923075878189741996408742034751745418060139459593933667526792085704942373611434622181 : Int) * 224430469043838251159354305591012749088352372624759368088878488137673677889253474463554015875408914895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082F01LogY ^ 2) * q11EdgeS000G008082F01LogH2)) = q11EdgeS000G008082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F01LogY ^ 2) 1 4 q11EdgeS000G008082F01LogH2 q11EdgeS000G008082F01LogH1 q11EdgeS000G008082F01LogH2_exact hBridge32
theorem q11EdgeS000G008082F01LogH0_exact : hsum (q11EdgeS000G008082F01LogY ^ 2) 0 6 = q11EdgeS000G008082F01LogH0 := by
  have hBridge1 : q11EdgeS000G008082F01LogY = N3.frac (-50898118093) (2148125137459) := rfl
  have hInt2 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50898118093 : Int) * (-50898118093 : Int) * (4614441606183247644976681 : Int) = (2590618425408973956649 : Int) * 2148125137459 * 2148125137459 := rfl
  have hBridge6 : (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) = N3.frac (2590618425408973956649) (4614441606183247644976681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F01LogY ^ 2) = (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) := pow_two q11EdgeS000G008082F01LogY
  have hBridge8 : (q11EdgeS000G008082F01LogY ^ 2) = N3.frac (2590618425408973956649) (4614441606183247644976681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F01LogH0 = N3.frac (1035815163929659964296401565280832851401356474705980322324789044881773644675483668104751925664831964841062220649983061776394964) (1035621294051108618997297510992644581111110194611844696765247935457597245241138072631494038992685819123246802340315511788563495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F01LogH1 = N3.frac (74835366200539387923075878189741996408742034751745418060139459593933667526792085704942373611434622181) (224430469043838251159354305591012749088352372624759368088878488137673677889253474463554015875408914895) := rfl
  have hInt19 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (224430469043838251159354305591012749088352372624759368088878488137673677889253474463554015875408914895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1035621294051108618997297510992644581111110194611844696765247935457597245241138072631494038992685819123246802340315511788563495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2590618425408973956649 : Int) * (74835366200539387923075878189741996408742034751745418060139459593933667526792085704942373611434622181 : Int) * (1035621294051108618997297510992644581111110194611844696765247935457597245241138072631494038992685819123246802340315511788563495 : Int) = (193869878551345299104054288188270290246280094135625559541109424176399434345595473257886672146145717815418309667549987831469 : Int) * 4614441606183247644976681 * 224430469043838251159354305591012749088352372624759368088878488137673677889253474463554015875408914895 := rfl
  have hBridge23 : ((q11EdgeS000G008082F01LogY ^ 2) * q11EdgeS000G008082F01LogH1) = N3.frac (193869878551345299104054288188270290246280094135625559541109424176399434345595473257886672146145717815418309667549987831469) (1035621294051108618997297510992644581111110194611844696765247935457597245241138072631494038992685819123246802340315511788563495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1035621294051108618997297510992644581111110194611844696765247935457597245241138072631494038992685819123246802340315511788563495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1035621294051108618997297510992644581111110194611844696765247935457597245241138072631494038992685819123246802340315511788563495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1035621294051108618997297510992644581111110194611844696765247935457597245241138072631494038992685819123246802340315511788563495 + (193869878551345299104054288188270290246280094135625559541109424176399434345595473257886672146145717815418309667549987831469 : Int) * 1) * (1035621294051108618997297510992644581111110194611844696765247935457597245241138072631494038992685819123246802340315511788563495 : Int) = (1035815163929659964296401565280832851401356474705980322324789044881773644675483668104751925664831964841062220649983061776394964 : Int) * 1 * 1035621294051108618997297510992644581111110194611844696765247935457597245241138072631494038992685819123246802340315511788563495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082F01LogY ^ 2) * q11EdgeS000G008082F01LogH1)) = N3.frac (1035815163929659964296401565280832851401356474705980322324789044881773644675483668104751925664831964841062220649983061776394964) (1035621294051108618997297510992644581111110194611844696765247935457597245241138072631494038992685819123246802340315511788563495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1035621294051108618997297510992644581111110194611844696765247935457597245241138072631494038992685819123246802340315511788563495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1035621294051108618997297510992644581111110194611844696765247935457597245241138072631494038992685819123246802340315511788563495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1035815163929659964296401565280832851401356474705980322324789044881773644675483668104751925664831964841062220649983061776394964 : Int) * 1035621294051108618997297510992644581111110194611844696765247935457597245241138072631494038992685819123246802340315511788563495 = (1035815163929659964296401565280832851401356474705980322324789044881773644675483668104751925664831964841062220649983061776394964 : Int) * 1035621294051108618997297510992644581111110194611844696765247935457597245241138072631494038992685819123246802340315511788563495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082F01LogY ^ 2) * q11EdgeS000G008082F01LogH1)) = q11EdgeS000G008082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F01LogY ^ 2) 0 5 q11EdgeS000G008082F01LogH1 q11EdgeS000G008082F01LogH0 q11EdgeS000G008082F01LogH1_exact hBridge32
theorem q11EdgeS000G008082F01LogP0_exact : (q11EdgeS000G008082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G008082F01LogP0 := by
  have hBridge1 : q11EdgeS000G008082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G008082F01LogP1_exact : (q11EdgeS000G008082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G008082F01LogP1 := by
  have hBridge1 : q11EdgeS000G008082F01LogP1 = N3.frac (2590618425408973956649) (4614441606183247644976681) := rfl
  have hBridge2 : q11EdgeS000G008082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082F01LogY = N3.frac (-50898118093) (2148125137459) := rfl
  have hInt4 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50898118093 : Int) * (-50898118093 : Int) * (4614441606183247644976681 : Int) = (2590618425408973956649 : Int) * 2148125137459 * 2148125137459 := rfl
  have hBridge8 : (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) = N3.frac (2590618425408973956649) (4614441606183247644976681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F01LogY ^ 2) = (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) := pow_two q11EdgeS000G008082F01LogY
  have hBridge10 : (q11EdgeS000G008082F01LogY ^ 2) = N3.frac (2590618425408973956649) (4614441606183247644976681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2590618425408973956649 : Int) * (4614441606183247644976681 : Int) = (2590618425408973956649 : Int) * 1 * 4614441606183247644976681 := rfl
  have hBridge15 : (q11EdgeS000G008082F01LogP0 * (q11EdgeS000G008082F01LogY ^ 2)) = N3.frac (2590618425408973956649) (4614441606183247644976681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2590618425408973956649 : Int) * 4614441606183247644976681 = (2590618425408973956649 : Int) * 4614441606183247644976681 := rfl
  have hBridge19 : (q11EdgeS000G008082F01LogP0 * (q11EdgeS000G008082F01LogY ^ 2)) = q11EdgeS000G008082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F01LogY ^ 2) 0 q11EdgeS000G008082F01LogP0 q11EdgeS000G008082F01LogP1 q11EdgeS000G008082F01LogP0_exact hBridge19
theorem q11EdgeS000G008082F01LogP2_exact : (q11EdgeS000G008082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G008082F01LogP2 := by
  have hBridge1 : q11EdgeS000G008082F01LogP2 = N3.frac (6711303826068471560047361012867138131309201) (21293071336875030350397407111768871721333033775761) := rfl
  have hBridge2 : q11EdgeS000G008082F01LogP1 = N3.frac (2590618425408973956649) (4614441606183247644976681) := rfl
  have hBridge3 : q11EdgeS000G008082F01LogY = N3.frac (-50898118093) (2148125137459) := rfl
  have hInt4 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50898118093 : Int) * (-50898118093 : Int) * (4614441606183247644976681 : Int) = (2590618425408973956649 : Int) * 2148125137459 * 2148125137459 := rfl
  have hBridge8 : (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) = N3.frac (2590618425408973956649) (4614441606183247644976681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F01LogY ^ 2) = (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) := pow_two q11EdgeS000G008082F01LogY
  have hBridge10 : (q11EdgeS000G008082F01LogY ^ 2) = N3.frac (2590618425408973956649) (4614441606183247644976681) := hBridge9.trans hBridge8
  have hInt11 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21293071336875030350397407111768871721333033775761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2590618425408973956649 : Int) * (2590618425408973956649 : Int) * (21293071336875030350397407111768871721333033775761 : Int) = (6711303826068471560047361012867138131309201 : Int) * 4614441606183247644976681 * 4614441606183247644976681 := rfl
  have hBridge15 : (q11EdgeS000G008082F01LogP1 * (q11EdgeS000G008082F01LogY ^ 2)) = N3.frac (6711303826068471560047361012867138131309201) (21293071336875030350397407111768871721333033775761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21293071336875030350397407111768871721333033775761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21293071336875030350397407111768871721333033775761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6711303826068471560047361012867138131309201 : Int) * 21293071336875030350397407111768871721333033775761 = (6711303826068471560047361012867138131309201 : Int) * 21293071336875030350397407111768871721333033775761 := rfl
  have hBridge19 : (q11EdgeS000G008082F01LogP1 * (q11EdgeS000G008082F01LogY ^ 2)) = q11EdgeS000G008082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F01LogY ^ 2) 1 q11EdgeS000G008082F01LogP1 q11EdgeS000G008082F01LogP2 q11EdgeS000G008082F01LogP1_exact hBridge19
theorem q11EdgeS000G008082F01LogP3_exact : (q11EdgeS000G008082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G008082F01LogP3 := by
  have hBridge1 : q11EdgeS000G008082F01LogP3 = N3.frac (17386427350330726215067982236464768943252863163939169039388827449) (98255634300304087248189371851575834761192969227876869092609896318228029241) := rfl
  have hBridge2 : q11EdgeS000G008082F01LogP2 = N3.frac (6711303826068471560047361012867138131309201) (21293071336875030350397407111768871721333033775761) := rfl
  have hBridge3 : q11EdgeS000G008082F01LogY = N3.frac (-50898118093) (2148125137459) := rfl
  have hInt4 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50898118093 : Int) * (-50898118093 : Int) * (4614441606183247644976681 : Int) = (2590618425408973956649 : Int) * 2148125137459 * 2148125137459 := rfl
  have hBridge8 : (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) = N3.frac (2590618425408973956649) (4614441606183247644976681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F01LogY ^ 2) = (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) := pow_two q11EdgeS000G008082F01LogY
  have hBridge10 : (q11EdgeS000G008082F01LogY ^ 2) = N3.frac (2590618425408973956649) (4614441606183247644976681) := hBridge9.trans hBridge8
  have hInt11 : (21293071336875030350397407111768871721333033775761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98255634300304087248189371851575834761192969227876869092609896318228029241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6711303826068471560047361012867138131309201 : Int) * (2590618425408973956649 : Int) * (98255634300304087248189371851575834761192969227876869092609896318228029241 : Int) = (17386427350330726215067982236464768943252863163939169039388827449 : Int) * 21293071336875030350397407111768871721333033775761 * 4614441606183247644976681 := rfl
  have hBridge15 : (q11EdgeS000G008082F01LogP2 * (q11EdgeS000G008082F01LogY ^ 2)) = N3.frac (17386427350330726215067982236464768943252863163939169039388827449) (98255634300304087248189371851575834761192969227876869092609896318228029241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98255634300304087248189371851575834761192969227876869092609896318228029241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98255634300304087248189371851575834761192969227876869092609896318228029241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17386427350330726215067982236464768943252863163939169039388827449 : Int) * 98255634300304087248189371851575834761192969227876869092609896318228029241 = (17386427350330726215067982236464768943252863163939169039388827449 : Int) * 98255634300304087248189371851575834761192969227876869092609896318228029241 := rfl
  have hBridge19 : (q11EdgeS000G008082F01LogP2 * (q11EdgeS000G008082F01LogY ^ 2)) = q11EdgeS000G008082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F01LogY ^ 2) 2 q11EdgeS000G008082F01LogP2 q11EdgeS000G008082F01LogP3 q11EdgeS000G008082F01LogP2_exact hBridge19
theorem q11EdgeS000G008082F01LogP4_exact : (q11EdgeS000G008082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G008082F01LogP4 := by
  have hBridge1 : q11EdgeS000G008082F01LogP4 = N3.frac (45041599045801305161840773768252238105522491227318304893284233827313237115582267258401) (453394886957248992241119809274773230481519944696483571896724218459946824018693887805159628031129121) := rfl
  have hBridge2 : q11EdgeS000G008082F01LogP3 = N3.frac (17386427350330726215067982236464768943252863163939169039388827449) (98255634300304087248189371851575834761192969227876869092609896318228029241) := rfl
  have hBridge3 : q11EdgeS000G008082F01LogY = N3.frac (-50898118093) (2148125137459) := rfl
  have hInt4 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50898118093 : Int) * (-50898118093 : Int) * (4614441606183247644976681 : Int) = (2590618425408973956649 : Int) * 2148125137459 * 2148125137459 := rfl
  have hBridge8 : (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) = N3.frac (2590618425408973956649) (4614441606183247644976681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F01LogY ^ 2) = (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) := pow_two q11EdgeS000G008082F01LogY
  have hBridge10 : (q11EdgeS000G008082F01LogY ^ 2) = N3.frac (2590618425408973956649) (4614441606183247644976681) := hBridge9.trans hBridge8
  have hInt11 : (98255634300304087248189371851575834761192969227876869092609896318228029241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (453394886957248992241119809274773230481519944696483571896724218459946824018693887805159628031129121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17386427350330726215067982236464768943252863163939169039388827449 : Int) * (2590618425408973956649 : Int) * (453394886957248992241119809274773230481519944696483571896724218459946824018693887805159628031129121 : Int) = (45041599045801305161840773768252238105522491227318304893284233827313237115582267258401 : Int) * 98255634300304087248189371851575834761192969227876869092609896318228029241 * 4614441606183247644976681 := rfl
  have hBridge15 : (q11EdgeS000G008082F01LogP3 * (q11EdgeS000G008082F01LogY ^ 2)) = N3.frac (45041599045801305161840773768252238105522491227318304893284233827313237115582267258401) (453394886957248992241119809274773230481519944696483571896724218459946824018693887805159628031129121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (453394886957248992241119809274773230481519944696483571896724218459946824018693887805159628031129121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (453394886957248992241119809274773230481519944696483571896724218459946824018693887805159628031129121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45041599045801305161840773768252238105522491227318304893284233827313237115582267258401 : Int) * 453394886957248992241119809274773230481519944696483571896724218459946824018693887805159628031129121 = (45041599045801305161840773768252238105522491227318304893284233827313237115582267258401 : Int) * 453394886957248992241119809274773230481519944696483571896724218459946824018693887805159628031129121 := rfl
  have hBridge19 : (q11EdgeS000G008082F01LogP3 * (q11EdgeS000G008082F01LogY ^ 2)) = q11EdgeS000G008082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F01LogY ^ 2) 3 q11EdgeS000G008082F01LogP3 q11EdgeS000G008082F01LogP4 q11EdgeS000G008082F01LogP3_exact hBridge19
theorem q11EdgeS000G008082F01LogP5_exact : (q11EdgeS000G008082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G008082F01LogP5 := by
  have hBridge1 : q11EdgeS000G008082F01LogP5 = N3.frac (116685596397936121016871498183017216623791467224856845211005554144996131134548059351139866610555422655058249) (2092164230406280038378378810086150668911333726488575144980298859510297465133612267942412199985223877016660206748112145027401) := rfl
  have hBridge2 : q11EdgeS000G008082F01LogP4 = N3.frac (45041599045801305161840773768252238105522491227318304893284233827313237115582267258401) (453394886957248992241119809274773230481519944696483571896724218459946824018693887805159628031129121) := rfl
  have hBridge3 : q11EdgeS000G008082F01LogY = N3.frac (-50898118093) (2148125137459) := rfl
  have hInt4 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50898118093 : Int) * (-50898118093 : Int) * (4614441606183247644976681 : Int) = (2590618425408973956649 : Int) * 2148125137459 * 2148125137459 := rfl
  have hBridge8 : (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) = N3.frac (2590618425408973956649) (4614441606183247644976681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F01LogY ^ 2) = (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) := pow_two q11EdgeS000G008082F01LogY
  have hBridge10 : (q11EdgeS000G008082F01LogY ^ 2) = N3.frac (2590618425408973956649) (4614441606183247644976681) := hBridge9.trans hBridge8
  have hInt11 : (453394886957248992241119809274773230481519944696483571896724218459946824018693887805159628031129121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2092164230406280038378378810086150668911333726488575144980298859510297465133612267942412199985223877016660206748112145027401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45041599045801305161840773768252238105522491227318304893284233827313237115582267258401 : Int) * (2590618425408973956649 : Int) * (2092164230406280038378378810086150668911333726488575144980298859510297465133612267942412199985223877016660206748112145027401 : Int) = (116685596397936121016871498183017216623791467224856845211005554144996131134548059351139866610555422655058249 : Int) * 453394886957248992241119809274773230481519944696483571896724218459946824018693887805159628031129121 * 4614441606183247644976681 := rfl
  have hBridge15 : (q11EdgeS000G008082F01LogP4 * (q11EdgeS000G008082F01LogY ^ 2)) = N3.frac (116685596397936121016871498183017216623791467224856845211005554144996131134548059351139866610555422655058249) (2092164230406280038378378810086150668911333726488575144980298859510297465133612267942412199985223877016660206748112145027401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2092164230406280038378378810086150668911333726488575144980298859510297465133612267942412199985223877016660206748112145027401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2092164230406280038378378810086150668911333726488575144980298859510297465133612267942412199985223877016660206748112145027401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116685596397936121016871498183017216623791467224856845211005554144996131134548059351139866610555422655058249 : Int) * 2092164230406280038378378810086150668911333726488575144980298859510297465133612267942412199985223877016660206748112145027401 = (116685596397936121016871498183017216623791467224856845211005554144996131134548059351139866610555422655058249 : Int) * 2092164230406280038378378810086150668911333726488575144980298859510297465133612267942412199985223877016660206748112145027401 := rfl
  have hBridge19 : (q11EdgeS000G008082F01LogP4 * (q11EdgeS000G008082F01LogY ^ 2)) = q11EdgeS000G008082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F01LogY ^ 2) 4 q11EdgeS000G008082F01LogP4 q11EdgeS000G008082F01LogP5 q11EdgeS000G008082F01LogP4_exact hBridge19
theorem q11EdgeS000G008082F01LogP6_exact : (q11EdgeS000G008082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G008082F01LogP6 := by
  have hBridge1 : q11EdgeS000G008082F01LogP6 = N3.frac (302287856008328317122149276760103645373315433770016894849838709093918787629470226597949860404627332289777255298379489807095847601) (9654169671755093060906868984644809582660433014180683104394335231193851662144527072895770299467914970120716213352667817031998343857016466610751036081) := rfl
  have hBridge2 : q11EdgeS000G008082F01LogP5 = N3.frac (116685596397936121016871498183017216623791467224856845211005554144996131134548059351139866610555422655058249) (2092164230406280038378378810086150668911333726488575144980298859510297465133612267942412199985223877016660206748112145027401) := rfl
  have hBridge3 : q11EdgeS000G008082F01LogY = N3.frac (-50898118093) (2148125137459) := rfl
  have hInt4 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50898118093 : Int) * (-50898118093 : Int) * (4614441606183247644976681 : Int) = (2590618425408973956649 : Int) * 2148125137459 * 2148125137459 := rfl
  have hBridge8 : (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) = N3.frac (2590618425408973956649) (4614441606183247644976681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F01LogY ^ 2) = (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) := pow_two q11EdgeS000G008082F01LogY
  have hBridge10 : (q11EdgeS000G008082F01LogY ^ 2) = N3.frac (2590618425408973956649) (4614441606183247644976681) := hBridge9.trans hBridge8
  have hInt11 : (2092164230406280038378378810086150668911333726488575144980298859510297465133612267942412199985223877016660206748112145027401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9654169671755093060906868984644809582660433014180683104394335231193851662144527072895770299467914970120716213352667817031998343857016466610751036081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116685596397936121016871498183017216623791467224856845211005554144996131134548059351139866610555422655058249 : Int) * (2590618425408973956649 : Int) * (9654169671755093060906868984644809582660433014180683104394335231193851662144527072895770299467914970120716213352667817031998343857016466610751036081 : Int) = (302287856008328317122149276760103645373315433770016894849838709093918787629470226597949860404627332289777255298379489807095847601 : Int) * 2092164230406280038378378810086150668911333726488575144980298859510297465133612267942412199985223877016660206748112145027401 * 4614441606183247644976681 := rfl
  have hBridge15 : (q11EdgeS000G008082F01LogP5 * (q11EdgeS000G008082F01LogY ^ 2)) = N3.frac (302287856008328317122149276760103645373315433770016894849838709093918787629470226597949860404627332289777255298379489807095847601) (9654169671755093060906868984644809582660433014180683104394335231193851662144527072895770299467914970120716213352667817031998343857016466610751036081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9654169671755093060906868984644809582660433014180683104394335231193851662144527072895770299467914970120716213352667817031998343857016466610751036081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9654169671755093060906868984644809582660433014180683104394335231193851662144527072895770299467914970120716213352667817031998343857016466610751036081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (302287856008328317122149276760103645373315433770016894849838709093918787629470226597949860404627332289777255298379489807095847601 : Int) * 9654169671755093060906868984644809582660433014180683104394335231193851662144527072895770299467914970120716213352667817031998343857016466610751036081 = (302287856008328317122149276760103645373315433770016894849838709093918787629470226597949860404627332289777255298379489807095847601 : Int) * 9654169671755093060906868984644809582660433014180683104394335231193851662144527072895770299467914970120716213352667817031998343857016466610751036081 := rfl
  have hBridge19 : (q11EdgeS000G008082F01LogP5 * (q11EdgeS000G008082F01LogY ^ 2)) = q11EdgeS000G008082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F01LogY ^ 2) 5 q11EdgeS000G008082F01LogP5 q11EdgeS000G008082F01LogP6 q11EdgeS000G008082F01LogP5_exact hBridge19
def q11EdgeS000G008082F01LogPositive : QI := ⟨((749094919155 : Rat) / 274877906944), ((1498189838311 : Rat) / 549755813888)⟩
theorem q11EdgeS000G008082F01LogPositive_exact : logPos q11EdgeS000G008082F01LogArgument q11EdgeS000G008082F01LogK = q11EdgeS000G008082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G008082F01LogArgument q11EdgeS000G008082F01LogK q11EdgeS000G008082F01LogDown q11EdgeS000G008082F01LogUp q11EdgeS000G008082F01LogY q11EdgeS000G008082F01LogH0 q11EdgeS000G008082F01LogP6 q11EdgeS000G008082F01LogPositive
    q11EdgeS000G008082F01LogDown_exact q11EdgeS000G008082F01LogUp_exact q11EdgeS000G008082F01LogY_exact q11EdgeS000G008082F01LogH0_exact q11EdgeS000G008082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F01LogDown = N3.frac (1048613509683) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G008082F01LogUp = N3.frac (262153377421) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G008082F01LogY = N3.frac (-50898118093) (2148125137459) := rfl
  have hBridge7 : q11EdgeS000G008082F01LogH0 = N3.frac (1035815163929659964296401565280832851401356474705980322324789044881773644675483668104751925664831964841062220649983061776394964) (1035621294051108618997297510992644581111110194611844696765247935457597245241138072631494038992685819123246802340315511788563495) := rfl
  have hBridge8 : q11EdgeS000G008082F01LogP6 = N3.frac (302287856008328317122149276760103645373315433770016894849838709093918787629470226597949860404627332289777255298379489807095847601) (9654169671755093060906868984644809582660433014180683104394335231193851662144527072895770299467914970120716213352667817031998343857016466610751036081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1048613509683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048613509682 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G008082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2148125137459 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2148125137458 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50898118093 : Int) * 1 < (0 : Int) * 2148125137459 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50898118092 rfl
  have hBridge16 : q11EdgeS000G008082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G008082F01LogY) = N3.frac (50898118093) (2148125137459) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50898118093) (2148125137459))
  have hInt18 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1035621294051108618997297510992644581111110194611844696765247935457597245241138072631494038992685819123246802340315511788563495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2224644134639005161154909374550593204337235061752665130388408394009067042499479455873126458363702331099724548139672461658237892641024459205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50898118093 : Int) * (1035815163929659964296401565280832851401356474705980322324789044881773644675483668104751925664831964841062220649983061776394964 : Int) * (2224644134639005161154909374550593204337235061752665130388408394009067042499479455873126458363702331099724548139672461658237892641024459205 : Int) = (-52721042536211986808092410524613879180020162389975153899021317107705192189987788401088481006957774883481608882203661096744665237482483652 : Int) * 2148125137459 * 1035621294051108618997297510992644581111110194611844696765247935457597245241138072631494038992685819123246802340315511788563495 := rfl
  have hBridge22 : (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogH0) = N3.frac (-52721042536211986808092410524613879180020162389975153899021317107705192189987788401088481006957774883481608882203661096744665237482483652) (2224644134639005161154909374550593204337235061752665130388408394009067042499479455873126458363702331099724548139672461658237892641024459205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2224644134639005161154909374550593204337235061752665130388408394009067042499479455873126458363702331099724548139672461658237892641024459205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2224644134639005161154909374550593204337235061752665130388408394009067042499479455873126458363702331099724548139672461658237892641024459205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-52721042536211986808092410524613879180020162389975153899021317107705192189987788401088481006957774883481608882203661096744665237482483652 : Int) * (2224644134639005161154909374550593204337235061752665130388408394009067042499479455873126458363702331099724548139672461658237892641024459205 : Int) = (-105442085072423973616184821049227758360040324779950307798042634215410384379975576802176962013915549766963217764407322193489330474964967304 : Int) * 1 * 2224644134639005161154909374550593204337235061752665130388408394009067042499479455873126458363702331099724548139672461658237892641024459205 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogH0)) = N3.frac (-105442085072423973616184821049227758360040324779950307798042634215410384379975576802176962013915549766963217764407322193489330474964967304) (2224644134639005161154909374550593204337235061752665130388408394009067042499479455873126458363702331099724548139672461658237892641024459205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9654169671755093060906868984644809582660433014180683104394335231193851662144527072895770299467914970120716213352667817031998343857016466610751036081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20738364553191418191243904996837435345043323091507341589889600215449219146419867845188773487724204439750687393631729525706226903799313845579846053228724793658179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50898118093 : Int) * (302287856008328317122149276760103645373315433770016894849838709093918787629470226597949860404627332289777255298379489807095847601 : Int) * (20738364553191418191243904996837435345043323091507341589889600215449219146419867845188773487724204439750687393631729525706226903799313845579846053228724793658179 : Int) = (15385882993191674276399107794510295773130802018965840116672254117464951480916163120409921626567586722540634836842329223730654240565628744893 : Int) * 2148125137459 * 9654169671755093060906868984644809582660433014180683104394335231193851662144527072895770299467914970120716213352667817031998343857016466610751036081 := rfl
  have hBridge32 : ((-q11EdgeS000G008082F01LogY) * q11EdgeS000G008082F01LogP6) = N3.frac (15385882993191674276399107794510295773130802018965840116672254117464951480916163120409921626567586722540634836842329223730654240565628744893) (20738364553191418191243904996837435345043323091507341589889600215449219146419867845188773487724204439750687393631729525706226903799313845579846053228724793658179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2148125137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50898118093 : Int) * (-50898118093 : Int) * (4614441606183247644976681 : Int) = (2590618425408973956649 : Int) * 2148125137459 * 2148125137459 := rfl
  have hBridge37 : (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) = N3.frac (2590618425408973956649) (4614441606183247644976681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G008082F01LogY ^ 2) = (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogY) := pow_two q11EdgeS000G008082F01LogY
  have hBridge39 : (q11EdgeS000G008082F01LogY ^ 2) = N3.frac (2590618425408973956649) (4614441606183247644976681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4614441606183247644976681 - (2590618425408973956649 : Int) * 1) * (4614441606183247644976681 : Int) = (4611850987757838671020032 : Int) * 1 * 4614441606183247644976681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G008082F01LogY ^ 2)) = N3.frac (4611850987757838671020032) (4614441606183247644976681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20738364553191418191243904996837435345043323091507341589889600215449219146419867845188773487724204439750687393631729525706226903799313845579846053228724793658179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4614441606183247644976681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20726721716655713526581203366290044136931895194389078322312709315451360092754366872608478512740399743308688749939871436929492251967717309875904975844032158629888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4611850987757838671020032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (15385882993191674276399107794510295773130802018965840116672254117464951480916163120409921626567586722540634836842329223730654240565628744893 : Int) * 4614441606183247644976681 * (20726721716655713526581203366290044136931895194389078322312709315451360092754366872608478512740399743308688749939871436929492251967717309875904975844032158629888 : Int) = (15385882993191674276399107794510295773130802018965840116672254117464951480916163120409921626567586722540634836842329223730654240565628744893 : Int) * 20738364553191418191243904996837435345043323091507341589889600215449219146419867845188773487724204439750687393631729525706226903799313845579846053228724793658179 * (4611850987757838671020032 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G008082F01LogY) * q11EdgeS000G008082F01LogP6) / ((1 : Rat) - (q11EdgeS000G008082F01LogY ^ 2))) = N3.frac (15385882993191674276399107794510295773130802018965840116672254117464951480916163120409921626567586722540634836842329223730654240565628744893) (20726721716655713526581203366290044136931895194389078322312709315451360092754366872608478512740399743308688749939871436929492251967717309875904975844032158629888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20726721716655713526581203366290044136931895194389078322312709315451360092754366872608478512740399743308688749939871436929492251967717309875904975844032158629888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10363360858327856763290601683145022068465947597194539161156354657725680046377183436304239256370199871654344374969935718464746125983858654937952487922016079314944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (15385882993191674276399107794510295773130802018965840116672254117464951480916163120409921626567586722540634836842329223730654240565628744893 : Int) * (10363360858327856763290601683145022068465947597194539161156354657725680046377183436304239256370199871654344374969935718464746125983858654937952487922016079314944 : Int) = (15385882993191674276399107794510295773130802018965840116672254117464951480916163120409921626567586722540634836842329223730654240565628744893 : Int) * 1 * 20726721716655713526581203366290044136931895194389078322312709315451360092754366872608478512740399743308688749939871436929492251967717309875904975844032158629888 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G008082F01LogY) * q11EdgeS000G008082F01LogP6) / ((1 : Rat) - (q11EdgeS000G008082F01LogY ^ 2)))) = N3.frac (15385882993191674276399107794510295773130802018965840116672254117464951480916163120409921626567586722540634836842329223730654240565628744893) (10363360858327856763290601683145022068465947597194539161156354657725680046377183436304239256370199871654344374969935718464746125983858654937952487922016079314944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G008082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G008082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G008082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G008082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((262153377421 : Int) * 1099511627776 - (1048613509683 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G008082F01LogUp - q11EdgeS000G008082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048613509683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1048613509683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1048613509683 : Int) = (1 : Int) * 1099511627776 * (1048613509683 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G008082F01LogUp - q11EdgeS000G008082F01LogDown) / q11EdgeS000G008082F01LogDown) = N3.frac (1) (1048613509683) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2224644134639005161154909374550593204337235061752665130388408394009067042499479455873126458363702331099724548139672461658237892641024459205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10363360858327856763290601683145022068465947597194539161156354657725680046377183436304239256370199871654344374969935718464746125983858654937952487922016079314944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (189994949069344040660327697524325404588542372615233217954533168724970800850248362998911053033453664313662980207782154838520345643037408673862462278570294787440640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-105442085072423973616184821049227758360040324779950307798042634215410384379975576802176962013915549766963217764407322193489330474964967304 : Int) * 10363360858327856763290601683145022068465947597194539161156354657725680046377183436304239256370199871654344374969935718464746125983858654937952487922016079314944 - (15385882993191674276399107794510295773130802018965840116672254117464951480916163120409921626567586722540634836842329223730654240565628744893 : Int) * 2224644134639005161154909374550593204337235061752665130388408394009067042499479455873126458363702331099724548139672461658237892641024459205) * (189994949069344040660327697524325404588542372615233217954533168724970800850248362998911053033453664313662980207782154838520345643037408673862462278570294787440640 : Int) = (-9005244151713047385932646093621454378295992485554070506256860180868482674246322258407914424717867166121615016564301372829256398989808068905105640878820067897737 : Int) * 2224644134639005161154909374550593204337235061752665130388408394009067042499479455873126458363702331099724548139672461658237892641024459205 * 10363360858327856763290601683145022068465947597194539161156354657725680046377183436304239256370199871654344374969935718464746125983858654937952487922016079314944 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082F01LogY) * q11EdgeS000G008082F01LogP6) / ((1 : Rat) - (q11EdgeS000G008082F01LogY ^ 2))))) = N3.frac (-9005244151713047385932646093621454378295992485554070506256860180868482674246322258407914424717867166121615016564301372829256398989808068905105640878820067897737) (189994949069344040660327697524325404588542372615233217954533168724970800850248362998911053033453664313662980207782154838520345643037408673862462278570294787440640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G008082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (189994949069344040660327697524325404588542372615233217954533168724970800850248362998911053033453664313662980207782154838520345643037408673862462278570294787440640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (18119330317434696260483522179062405070165860425494500918820683357712822041535221385851960471482626372686670323160377010204348148635617129694219806534795264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-9005244151713047385932646093621454378295992485554070506256860180868482674246322258407914424717867166121615016564301372829256398989808068905105640878820067897737 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 189994949069344040660327697524325404588542372615233217954533168724970800850248362998911053033453664313662980207782154838520345643037408673862462278570294787440640) * (18119330317434696260483522179062405070165860425494500918820683357712822041535221385851960471482626372686670323160377010204348148635617129694219806534795264000000000000000000000 : Int) = (49378643886611162159473161670015714105684959916646836413573414149524025162743727494847170705990741696559995637331164447990930365652272434657821143195901995767318476308270038727 : Int) * 189994949069344040660327697524325404588542372615233217954533168724970800850248362998911053033453664313662980207782154838520345643037408673862462278570294787440640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082F01LogY) * q11EdgeS000G008082F01LogP6) / ((1 : Rat) - (q11EdgeS000G008082F01LogY ^ 2))))) + ((q11EdgeS000G008082F01LogK : Rat) * L2.lo)) = N3.frac (49378643886611162159473161670015714105684959916646836413573414149524025162743727494847170705990741696559995637331164447990930365652272434657821143195901995767318476308270038727) (18119330317434696260483522179062405070165860425494500918820683357712822041535221385851960471482626372686670323160377010204348148635617129694219806534795264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2224644134639005161154909374550593204337235061752665130388408394009067042499479455873126458363702331099724548139672461658237892641024459205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10363360858327856763290601683145022068465947597194539161156354657725680046377183436304239256370199871654344374969935718464746125983858654937952487922016079314944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (569984847208032121980983092572976213765627117845699653863599506174912402550745088996733159100360992940988940623346464515561036929112226021587386835710884362321920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-105442085072423973616184821049227758360040324779950307798042634215410384379975576802176962013915549766963217764407322193489330474964967304 : Int) * 10363360858327856763290601683145022068465947597194539161156354657725680046377183436304239256370199871654344374969935718464746125983858654937952487922016079314944 + (15385882993191674276399107794510295773130802018965840116672254117464951480916163120409921626567586722540634836842329223730654240565628744893 : Int) * 2224644134639005161154909374550593204337235061752665130388408394009067042499479455873126458363702331099724548139672461658237892641024459205) * (569984847208032121980983092572976213765627117845699653863599506174912402550745088996733159100360992940988940623346464515561036929112226021587386835710884362321920 : Int) = (-27015732455139142156105491151613278964484075599266078983726192320519205609905018822302598611252823555119753670770469579008299364916767992104944956174241041754981 : Int) * 2224644134639005161154909374550593204337235061752665130388408394009067042499479455873126458363702331099724548139672461658237892641024459205 * 10363360858327856763290601683145022068465947597194539161156354657725680046377183436304239256370199871654344374969935718464746125983858654937952487922016079314944 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082F01LogY) * q11EdgeS000G008082F01LogP6) / ((1 : Rat) - (q11EdgeS000G008082F01LogY ^ 2))))) = N3.frac (-27015732455139142156105491151613278964484075599266078983726192320519205609905018822302598611252823555119753670770469579008299364916767992104944956174241041754981) (569984847208032121980983092572976213765627117845699653863599506174912402550745088996733159100360992940988940623346464515561036929112226021587386835710884362321920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (569984847208032121980983092572976213765627117845699653863599506174912402550745088996733159100360992940988940623346464515561036929112226021587386835710884362321920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048613509683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (569984847208032121980983092572976213765627117845699653863599506174912402550745088996733159100360992940988940623346464515561036929112226021587386835710884362321920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-27015732455139142156105491151613278964484075599266078983726192320519205609905018822302598611252823555119753670770469579008299364916767992104944956174241041754981 : Int) * 1048613509683 + (1 : Int) * 569984847208032121980983092572976213765627117845699653863599506174912402550745088996733159100360992940988940623346464515561036929112226021587386835710884362321920) * (569984847208032121980983092572976213765627117845699653863599506174912402550745088996733159100360992940988940623346464515561036929112226021587386835710884362321920 : Int) = (-27015732454595581690838988158083790162149434532028915182394011716737073566256402984435550427217327547215360728659050946539348844712027971318816792890525562448741 : Int) * 569984847208032121980983092572976213765627117845699653863599506174912402550745088996733159100360992940988940623346464515561036929112226021587386835710884362321920 * 1048613509683 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082F01LogY) * q11EdgeS000G008082F01LogP6) / ((1 : Rat) - (q11EdgeS000G008082F01LogY ^ 2))))) + ((q11EdgeS000G008082F01LogUp - q11EdgeS000G008082F01LogDown) / q11EdgeS000G008082F01LogDown)) = N3.frac (-27015732454595581690838988158083790162149434532028915182394011716737073566256402984435550427217327547215360728659050946539348844712027971318816792890525562448741) (569984847208032121980983092572976213765627117845699653863599506174912402550745088996733159100360992940988940623346464515561036929112226021587386835710884362321920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G008082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (569984847208032121980983092572976213765627117845699653863599506174912402550745088996733159100360992940988940623346464515561036929112226021587386835710884362321920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (54357990952304088781450566537187215210497581276483502756462050073138466124605664157555881414447879118060010969481131030613044445906851389082659419604385792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-27015732454595581690838988158083790162149434532028915182394011716737073566256402984435550427217327547215360728659050946539348844712027971318816792890525562448741 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 569984847208032121980983092572976213765627117845699653863599506174912402550745088996733159100360992940988940623346464515561036929112226021587386835710884362321920) * (54357990952304088781450566537187215210497581276483502756462050073138466124605664157555881414447879118060010969481131030613044445906851389082659419604385792000000000000000000000 : Int) = (148135931659885324444312170853668653915705094450155391251317383456687002119389721476039299827889222456312106754278201094647265442617101545979645554437252757906167193007036253099 : Int) * 569984847208032121980983092572976213765627117845699653863599506174912402550745088996733159100360992940988940623346464515561036929112226021587386835710884362321920 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082F01LogY) * q11EdgeS000G008082F01LogP6) / ((1 : Rat) - (q11EdgeS000G008082F01LogY ^ 2))))) + ((q11EdgeS000G008082F01LogUp - q11EdgeS000G008082F01LogDown) / q11EdgeS000G008082F01LogDown)) + ((q11EdgeS000G008082F01LogK : Rat) * L2.hi)) = N3.frac (148135931659885324444312170853668653915705094450155391251317383456687002119389721476039299827889222456312106754278201094647265442617101545979645554437252757906167193007036253099) (54357990952304088781450566537187215210497581276483502756462050073138466124605664157555881414447879118060010969481131030613044445906851389082659419604385792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (18119330317434696260483522179062405070165860425494500918820683357712822041535221385851960471482626372686670323160377010204348148635617129694219806534795264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996379676620 : Int) * 18119330317434696260483522179062405070165860425494500918820683357712822041535221385851960471482626372686670323160377010204348148635617129694219806534795264000000000000000000000 ≤ (49378643886611162159473161670015714105684959916646836413573414149524025162743727494847170705990741696559995637331164447990930365652272434657821143195901995767318476308270038727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13332949377891814646581348897685101886408118084682461269990070665024263713973754557888775031067839349605812350661193496310795336736579336866594296463872348306081451294328881152 rfl
  have hInt115 : (49378643886611162159473161670015714105684959916646836413573414149524025162743727494847170705990741696559995637331164447990930365652272434657821143195901995767318476308270038727 : Int) * 1099511627776 < ((2996379676620 : Int)+1) * 18119330317434696260483522179062405070165860425494500918820683357712822041535221385851960471482626372686670323160377010204348148635617129694219806534795264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4786380939542881613902173281377303183757742340812039648830612692688558327561466827963185440414787023080857972499183513893552811899037792827625510070922915693918548705671118847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082F01LogY) * q11EdgeS000G008082F01LogP6) / ((1 : Rat) - (q11EdgeS000G008082F01LogY ^ 2))))) + ((q11EdgeS000G008082F01LogK : Rat) * L2.lo))) = N3.frac (2996379676620) 1099511627776 := root129_rdn_cert (2996379676620 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (54357990952304088781450566537187215210497581276483502756462050073138466124605664157555881414447879118060010969481131030613044445906851389082659419604385792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996379676622 : Int)-1) * 54357990952304088781450566537187215210497581276483502756462050073138466124605664157555881414447879118060010969481131030613044445906851389082659419604385792000000000000000000000 < (148135931659885324444312170853668653915705094450155391251317383456687002119389721476039299827889222456312106754278201094647265442617101545979645554437252757906167193007036253099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42637303440635136011173484837429659933875549429006072657752767429871492281013588749835516114743193686724839859037299148410950007362510569956752312668175020375194866325414477823 rfl
  have hInt119 : (148135931659885324444312170853668653915705094450155391251317383456687002119389721476039299827889222456312106754278201094647265442617101545979645554437252757906167193007036253099 : Int) * 1099511627776 ≤ (2996379676622 : Int) * 54357990952304088781450566537187215210497581276483502756462050073138466124605664157555881414447879118060010969481131030613044445906851389082659419604385792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11720687511668952770277081699757555276622031847477430098709282643266973843592075407720365299704685431335171110443831882202094438544340819125907106936210771624805133674585522176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082F01LogY) * q11EdgeS000G008082F01LogP6) / ((1 : Rat) - (q11EdgeS000G008082F01LogY ^ 2))))) + ((q11EdgeS000G008082F01LogUp - q11EdgeS000G008082F01LogDown) / q11EdgeS000G008082F01LogDown)) + ((q11EdgeS000G008082F01LogK : Rat) * L2.hi))) = N3.frac (2996379676622) 1099511627776 := root129_rup_cert (2996379676622 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G008082F01LogPositive.lo = N3.frac (749094919155) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G008082F01LogPositive.hi = N3.frac (1498189838311) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996379676620 : Int) * 274877906944 = (749094919155 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082F01LogY) * q11EdgeS000G008082F01LogP6) / ((1 : Rat) - (q11EdgeS000G008082F01LogY ^ 2))))) + ((q11EdgeS000G008082F01LogK : Rat) * L2.lo))) = q11EdgeS000G008082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996379676622 : Int) * 549755813888 = (1498189838311 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G008082F01LogY * q11EdgeS000G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082F01LogY) * q11EdgeS000G008082F01LogP6) / ((1 : Rat) - (q11EdgeS000G008082F01LogY ^ 2))))) + ((q11EdgeS000G008082F01LogUp - q11EdgeS000G008082F01LogDown) / q11EdgeS000G008082F01LogDown)) + ((q11EdgeS000G008082F01LogK : Rat) * L2.hi))) = q11EdgeS000G008082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G008082F01LogValue : QI := ⟨((749094919155 : Rat) / 274877906944), ((1498189838311 : Rat) / 549755813888)⟩
theorem q11EdgeS000G008082F01LogValue_exact : logI q11EdgeS000G008082F01LogArgument = q11EdgeS000G008082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G008082F01LogArgument q11EdgeS000G008082F01LogK q11EdgeS000G008082F01LogPositive q11EdgeS000G008082F01LogValue q11EdgeS000G008082F01LogK_exact q11EdgeS000G008082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F01LogArgument = N3.frac (381515802351647431074895812999144099236241641) (25002125246348756772881966719283316025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25002125246348756772881966719283316025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25002125246348756772881966719283316024999999 rfl
  have hInt7 : (0 : Int) * 25002125246348756772881966719283316025000000 < (381515802351647431074895812999144099236241641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381515802351647431074895812999144099236241640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G008082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082F01LogPositive.lo = N3.frac (749094919155) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G008082F01LogPositive.hi = N3.frac (1498189838311) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G008082F01LogValue.lo = N3.frac (749094919155) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G008082F01LogValue.hi = N3.frac (1498189838311) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749094919155 : Int) * 274877906944 = (749094919155 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G008082F01LogPositive.lo = q11EdgeS000G008082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1498189838311 : Int) * 549755813888 = (1498189838311 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G008082F01LogPositive.hi = q11EdgeS000G008082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G008082F01AtanMagnitude : Rat := ((19532286859655810387629 : Rat) / 74648400950000000000)
def q11EdgeS000G008082F01AtanReduced : Rat := ((74648400950000000000 : Rat) / 19532286859655810387629)
def q11EdgeS000G008082F01AtanRatio : Rat := ((74648400950000000000 : Rat) / 19532286859655810387629)
def q11EdgeS000G008082F01AtanDown : Rat := ((4202108305 : Rat) / 1099511627776)
def q11EdgeS000G008082F01AtanUp : Rat := ((2101054153 : Rat) / 549755813888)
def q11EdgeS000G008082F01AtanIndex : Nat := 0
theorem q11EdgeS000G008082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G008082F01AtanArgument = q11EdgeS000G008082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G008082F01AtanArgument = N3.frac (19532286859655810387629) (74648400950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt5 : (0 : Int) * 74648400950000000000 ≤ (19532286859655810387629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19532286859655810387629 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G008082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G008082F01AtanMagnitude = N3.frac (19532286859655810387629) (74648400950000000000) := rfl
  have hInt8 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19532286859655810387629 : Int) * 74648400950000000000 = (19532286859655810387629 : Int) * 74648400950000000000 := rfl
  have hBridge11 : q11EdgeS000G008082F01AtanArgument = q11EdgeS000G008082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G008082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G008082F01AtanMagnitude = q11EdgeS000G008082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G008082F01AtanMagnitude = N3.frac (19532286859655810387629) (74648400950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt5 : (1 : Int) * 74648400950000000000 < (19532286859655810387629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19457638458705810387628 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G008082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19532286859655810387629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19532286859655810387629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 74648400950000000000 * (19532286859655810387629 : Int) = (74648400950000000000 : Int) * 1 * (19532286859655810387629 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G008082F01AtanMagnitude) = N3.frac (74648400950000000000) (19532286859655810387629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G008082F01AtanReduced = N3.frac (74648400950000000000) (19532286859655810387629) := rfl
  have hInt14 : (19532286859655810387629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19532286859655810387629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (74648400950000000000 : Int) * 19532286859655810387629 = (74648400950000000000 : Int) * 19532286859655810387629 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G008082F01AtanMagnitude) = q11EdgeS000G008082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G008082F01AtanIndex_exact : atIdx q11EdgeS000G008082F01AtanReduced = q11EdgeS000G008082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G008082F01AtanReduced = N3.frac (74648400950000000000) (19532286859655810387629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19532286859655810387629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19532286859655810387628 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (74648400950000000000 : Int) * 8 < (1 : Int) * 19532286859655810387629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18935099652055810387628 rfl
  have hBridge13 : q11EdgeS000G008082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G008082F01AtanIndex]
theorem q11EdgeS000G008082F01AtanRatio_exact : (q11EdgeS000G008082F01AtanReduced - (q11EdgeS000G008082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G008082F01AtanReduced * ((q11EdgeS000G008082F01AtanIndex : Rat) / 4)) = q11EdgeS000G008082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G008082F01AtanReduced = N3.frac (74648400950000000000) (19532286859655810387629) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G008082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G008082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G008082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G008082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19532286859655810387629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19532286859655810387629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((74648400950000000000 : Int) * 1 - (0 : Int) * 19532286859655810387629) * (19532286859655810387629 : Int) = (74648400950000000000 : Int) * 19532286859655810387629 * 1 := rfl
  have hBridge16 : (q11EdgeS000G008082F01AtanReduced - ((q11EdgeS000G008082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (74648400950000000000) (19532286859655810387629) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19532286859655810387629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74648400950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19532286859655810387629 * 1 := rfl
  have hBridge22 : (q11EdgeS000G008082F01AtanReduced * ((q11EdgeS000G008082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G008082F01AtanReduced * ((q11EdgeS000G008082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19532286859655810387629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19532286859655810387629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (74648400950000000000 : Int) * 1 * (19532286859655810387629 : Int) = (74648400950000000000 : Int) * 19532286859655810387629 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082F01AtanReduced - ((q11EdgeS000G008082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082F01AtanReduced * ((q11EdgeS000G008082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (74648400950000000000) (19532286859655810387629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G008082F01AtanRatio = N3.frac (74648400950000000000) (19532286859655810387629) := rfl
  have hInt35 : (19532286859655810387629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19532286859655810387629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (74648400950000000000 : Int) * 19532286859655810387629 = (74648400950000000000 : Int) * 19532286859655810387629 := rfl
  have hBridge38 : ((q11EdgeS000G008082F01AtanReduced - ((q11EdgeS000G008082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082F01AtanReduced * ((q11EdgeS000G008082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G008082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G008082F01AtanDown_exact : rdn q11EdgeS000G008082F01AtanRatio = q11EdgeS000G008082F01AtanDown := by
  have hBridge1 : q11EdgeS000G008082F01AtanRatio = N3.frac (74648400950000000000) (19532286859655810387629) := rfl
  have hInt2 : 0 < (19532286859655810387629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4202108305 : Int) * 19532286859655810387629 ≤ (74648400950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10807954515838909841155 rfl
  have hInt4 : (74648400950000000000 : Int) * 1099511627776 < ((4202108305 : Int)+1) * 19532286859655810387629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8724332343816900546473 rfl
  have hBridge5 : (rdn q11EdgeS000G008082F01AtanRatio) = N3.frac (4202108305) 1099511627776 := root129_rdn_cert (4202108305 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082F01AtanDown = N3.frac (4202108305) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4202108305 : Int) * 1099511627776 = (4202108305 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G008082F01AtanRatio) = q11EdgeS000G008082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G008082F01AtanUp_exact : rup q11EdgeS000G008082F01AtanRatio = q11EdgeS000G008082F01AtanUp := by
  have hBridge1 : q11EdgeS000G008082F01AtanRatio = N3.frac (74648400950000000000) (19532286859655810387629) := rfl
  have hInt2 : 0 < (19532286859655810387629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4202108306 : Int)-1) * 19532286859655810387629 < (74648400950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10807954515838909841154 rfl
  have hInt4 : (74648400950000000000 : Int) * 1099511627776 ≤ (4202108306 : Int) * 19532286859655810387629 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8724332343816900546474 rfl
  have hBridge5 : (rup q11EdgeS000G008082F01AtanRatio) = N3.frac (4202108306) 1099511627776 := root129_rup_cert (4202108306 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082F01AtanUp = N3.frac (2101054153) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4202108306 : Int) * 549755813888 = (2101054153 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G008082F01AtanRatio) = q11EdgeS000G008082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G008082F01AtanH0 : Rat := ((1789490453044747204410858913399750158901188992969320185370286621267756425453528657275274761476840053655395566543316328221793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G008082F01AtanH1 : Rat := ((493408681233443209098918607820886036092698190191887494645987488615721233721397863840434724924921791 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G008082F01AtanH2 : Rat := ((1224412241681317936716100042885865162066914440506900394225886326293744969893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G008082F01AtanH3 : Rat := ((144687018406672713619465647247538072798542094259199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G008082F01AtanH4 : Rat := ((13298025096333058372010711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G008082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082F01AtanP1 : Rat := ((17657714206949973025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G008082F01AtanP2 : Rat := ((311794871014322914794621035048227650625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G008082F01AtanP3 : Rat := ((5505584723563744078837268580651776679956463120902874390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G008082F01AtanP4 : Rat := ((97216041590838263741670860121711212337105979075764478812837700034807062890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G008082F01AtanP5 : Rat := ((1716613078741984266228250698639801848658572576213963074531820957202359207609032757544322275390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G008082F01AtanP6 : Rat := ((30311463148338468305574154387792710636728754970266089859127993264191910610384841730398688982815754665246465087890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G008082F01AtanH6_exact : hsum (-q11EdgeS000G008082F01AtanDown ^ 2) 6 0 = q11EdgeS000G008082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G008082F01AtanDown = N3.frac (4202108305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4202108305 : Int) * (4202108305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17657714206949973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F01AtanDown ^ 2) = (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) := pow_two q11EdgeS000G008082F01AtanDown
  have hBridge8 : (q11EdgeS000G008082F01AtanDown ^ 2) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F01AtanDown ^ 2)) = N3.frac (-17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G008082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G008082F01AtanH5_exact : hsum (-q11EdgeS000G008082F01AtanDown ^ 2) 5 1 = q11EdgeS000G008082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G008082F01AtanDown = N3.frac (4202108305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4202108305 : Int) * (4202108305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17657714206949973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F01AtanDown ^ 2) = (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) := pow_two q11EdgeS000G008082F01AtanDown
  have hBridge8 : (q11EdgeS000G008082F01AtanDown ^ 2) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F01AtanDown ^ 2)) = N3.frac (-17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17657714206949973025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F01AtanDown ^ 2)) * q11EdgeS000G008082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082F01AtanDown ^ 2)) * q11EdgeS000G008082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082F01AtanDown ^ 2)) * q11EdgeS000G008082F01AtanH6)) = q11EdgeS000G008082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F01AtanDown ^ 2) 5 0 q11EdgeS000G008082F01AtanH6 q11EdgeS000G008082F01AtanH5 q11EdgeS000G008082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8cff5de499a4fc67 : q11EdgeS000G008082F01AtanH4 = N3.frac (13298025096333058372010711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G008082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F01AtanH4_exact : hsum (-q11EdgeS000G008082F01AtanDown ^ 2) 4 2 = q11EdgeS000G008082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G008082F01AtanDown = N3.frac (4202108305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4202108305 : Int) * (4202108305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17657714206949973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F01AtanDown ^ 2) = (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) := pow_two q11EdgeS000G008082F01AtanDown
  have hBridge8 : (q11EdgeS000G008082F01AtanDown ^ 2) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F01AtanDown ^ 2)) = N3.frac (-17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F01AtanH4 = N3.frac (13298025096333058372010711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8cff5de499a4fc67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17657714206949973025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17657714206949973025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F01AtanDown ^ 2)) * q11EdgeS000G008082F01AtanH5) = N3.frac (-17657714206949973025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17657714206949973025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298025096333058372010711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082F01AtanDown ^ 2)) * q11EdgeS000G008082F01AtanH5)) = N3.frac (13298025096333058372010711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298025096333058372010711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298025096333058372010711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082F01AtanDown ^ 2)) * q11EdgeS000G008082F01AtanH5)) = q11EdgeS000G008082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F01AtanDown ^ 2) 4 1 q11EdgeS000G008082F01AtanH5 q11EdgeS000G008082F01AtanH4 q11EdgeS000G008082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2b40c1e3f1af679d : q11EdgeS000G008082F01AtanH3 = N3.frac (144687018406672713619465647247538072798542094259199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G008082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F01AtanH3_exact : hsum (-q11EdgeS000G008082F01AtanDown ^ 2) 3 3 = q11EdgeS000G008082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G008082F01AtanDown = N3.frac (4202108305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4202108305 : Int) * (4202108305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17657714206949973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F01AtanDown ^ 2) = (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) := pow_two q11EdgeS000G008082F01AtanDown
  have hBridge8 : (q11EdgeS000G008082F01AtanDown ^ 2) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F01AtanDown ^ 2)) = N3.frac (-17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F01AtanH3 = N3.frac (144687018406672713619465647247538072798542094259199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b40c1e3f1af679d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F01AtanH4 = N3.frac (13298025096333058372010711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8cff5de499a4fc67
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17657714206949973025 : Int) * (13298025096333058372010711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-234812726667897528450170196278021056461070775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F01AtanDown ^ 2)) * q11EdgeS000G008082F01AtanH4) = N3.frac (-234812726667897528450170196278021056461070775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-234812726667897528450170196278021056461070775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144687018406672713619465647247538072798542094259199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082F01AtanDown ^ 2)) * q11EdgeS000G008082F01AtanH4)) = N3.frac (144687018406672713619465647247538072798542094259199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144687018406672713619465647247538072798542094259199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144687018406672713619465647247538072798542094259199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082F01AtanDown ^ 2)) * q11EdgeS000G008082F01AtanH4)) = q11EdgeS000G008082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F01AtanDown ^ 2) 3 2 q11EdgeS000G008082F01AtanH4 q11EdgeS000G008082F01AtanH3 q11EdgeS000G008082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bd39a3da2b523609 : q11EdgeS000G008082F01AtanH2 = N3.frac (1224412241681317936716100042885865162066914440506900394225886326293744969893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G008082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F01AtanH2_exact : hsum (-q11EdgeS000G008082F01AtanDown ^ 2) 2 4 = q11EdgeS000G008082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G008082F01AtanDown = N3.frac (4202108305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4202108305 : Int) * (4202108305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17657714206949973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F01AtanDown ^ 2) = (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) := pow_two q11EdgeS000G008082F01AtanDown
  have hBridge8 : (q11EdgeS000G008082F01AtanDown ^ 2) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F01AtanDown ^ 2)) = N3.frac (-17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F01AtanH2 = N3.frac (1224412241681317936716100042885865162066914440506900394225886326293744969893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bd39a3da2b523609
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F01AtanH3 = N3.frac (144687018406672713619465647247538072798542094259199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b40c1e3f1af679d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17657714206949973025 : Int) * (144687018406672713619465647247538072798542094259199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2554842020480737025025025795473880306380005580708750477354240408106975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F01AtanDown ^ 2)) * q11EdgeS000G008082F01AtanH3) = N3.frac (-2554842020480737025025025795473880306380005580708750477354240408106975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2554842020480737025025025795473880306380005580708750477354240408106975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224412241681317936716100042885865162066914440506900394225886326293744969893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082F01AtanDown ^ 2)) * q11EdgeS000G008082F01AtanH3)) = N3.frac (1224412241681317936716100042885865162066914440506900394225886326293744969893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224412241681317936716100042885865162066914440506900394225886326293744969893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224412241681317936716100042885865162066914440506900394225886326293744969893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082F01AtanDown ^ 2)) * q11EdgeS000G008082F01AtanH3)) = q11EdgeS000G008082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F01AtanDown ^ 2) 2 3 q11EdgeS000G008082F01AtanH3 q11EdgeS000G008082F01AtanH2 q11EdgeS000G008082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_aa926c7acabf8614 : q11EdgeS000G008082F01AtanH1 = N3.frac (493408681233443209098918607820886036092698190191887494645987488615721233721397863840434724924921791) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G008082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F01AtanH1_exact : hsum (-q11EdgeS000G008082F01AtanDown ^ 2) 1 5 = q11EdgeS000G008082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G008082F01AtanDown = N3.frac (4202108305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4202108305 : Int) * (4202108305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17657714206949973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F01AtanDown ^ 2) = (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) := pow_two q11EdgeS000G008082F01AtanDown
  have hBridge8 : (q11EdgeS000G008082F01AtanDown ^ 2) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F01AtanDown ^ 2)) = N3.frac (-17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F01AtanH1 = N3.frac (493408681233443209098918607820886036092698190191887494645987488615721233721397863840434724924921791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aa926c7acabf8614
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F01AtanH2 = N3.frac (1224412241681317936716100042885865162066914440506900394225886326293744969893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bd39a3da2b523609
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17657714206949973025 : Int) * (1224412241681317936716100042885865162066914440506900394225886326293744969893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-4324064287019934331406304280502380526554472499295211779122791211522933930103214869517157427265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F01AtanDown ^ 2)) * q11EdgeS000G008082F01AtanH2) = N3.frac (-4324064287019934331406304280502380526554472499295211779122791211522933930103214869517157427265) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-4324064287019934331406304280502380526554472499295211779122791211522933930103214869517157427265 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493408681233443209098918607820886036092698190191887494645987488615721233721397863840434724924921791 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082F01AtanDown ^ 2)) * q11EdgeS000G008082F01AtanH2)) = N3.frac (493408681233443209098918607820886036092698190191887494645987488615721233721397863840434724924921791) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493408681233443209098918607820886036092698190191887494645987488615721233721397863840434724924921791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493408681233443209098918607820886036092698190191887494645987488615721233721397863840434724924921791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082F01AtanDown ^ 2)) * q11EdgeS000G008082F01AtanH2)) = q11EdgeS000G008082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F01AtanDown ^ 2) 1 4 q11EdgeS000G008082F01AtanH2 q11EdgeS000G008082F01AtanH1 q11EdgeS000G008082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5202946213c66612 : q11EdgeS000G008082F01AtanH0 = N3.frac (1789490453044747204410858913399750158901188992969320185370286621267756425453528657275274761476840053655395566543316328221793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G008082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F01AtanH0_exact : hsum (-q11EdgeS000G008082F01AtanDown ^ 2) 0 6 = q11EdgeS000G008082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G008082F01AtanDown = N3.frac (4202108305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4202108305 : Int) * (4202108305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17657714206949973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F01AtanDown ^ 2) = (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) := pow_two q11EdgeS000G008082F01AtanDown
  have hBridge8 : (q11EdgeS000G008082F01AtanDown ^ 2) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F01AtanDown ^ 2)) = N3.frac (-17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F01AtanH0 = N3.frac (1789490453044747204410858913399750158901188992969320185370286621267756425453528657275274761476840053655395566543316328221793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5202946213c66612
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F01AtanH1 = N3.frac (493408681233443209098918607820886036092698190191887494645987488615721233721397863840434724924921791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aa926c7acabf8614
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17657714206949973025 : Int) * (493408681233443209098918607820886036092698190191887494645987488615721233721397863840434724924921791 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-8712469480448220693072798337070009297121461331709021360312814912376604142290603069468346295463529685331633797684687775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F01AtanDown ^ 2)) * q11EdgeS000G008082F01AtanH1) = N3.frac (-8712469480448220693072798337070009297121461331709021360312814912376604142290603069468346295463529685331633797684687775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-8712469480448220693072798337070009297121461331709021360312814912376604142290603069468346295463529685331633797684687775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789490453044747204410858913399750158901188992969320185370286621267756425453528657275274761476840053655395566543316328221793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082F01AtanDown ^ 2)) * q11EdgeS000G008082F01AtanH1)) = N3.frac (1789490453044747204410858913399750158901188992969320185370286621267756425453528657275274761476840053655395566543316328221793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789490453044747204410858913399750158901188992969320185370286621267756425453528657275274761476840053655395566543316328221793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789490453044747204410858913399750158901188992969320185370286621267756425453528657275274761476840053655395566543316328221793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082F01AtanDown ^ 2)) * q11EdgeS000G008082F01AtanH1)) = q11EdgeS000G008082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F01AtanDown ^ 2) 0 5 q11EdgeS000G008082F01AtanH1 q11EdgeS000G008082F01AtanH0 q11EdgeS000G008082F01AtanH1_exact hBridge33
theorem q11EdgeS000G008082F01AtanP0_exact : (q11EdgeS000G008082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G008082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G008082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f889c4e608c5807f : q11EdgeS000G008082F01AtanP1 = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G008082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F01AtanP1_exact : (q11EdgeS000G008082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G008082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G008082F01AtanP1 = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f889c4e608c5807f
  have hBridge2 : q11EdgeS000G008082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082F01AtanDown = N3.frac (4202108305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4202108305 : Int) * (4202108305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17657714206949973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F01AtanDown ^ 2) = (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) := pow_two q11EdgeS000G008082F01AtanDown
  have hBridge10 : (q11EdgeS000G008082F01AtanDown ^ 2) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17657714206949973025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17657714206949973025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F01AtanP0 * (q11EdgeS000G008082F01AtanDown ^ 2)) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17657714206949973025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17657714206949973025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F01AtanP0 * (q11EdgeS000G008082F01AtanDown ^ 2)) = q11EdgeS000G008082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F01AtanDown ^ 2) 0 q11EdgeS000G008082F01AtanP0 q11EdgeS000G008082F01AtanP1 q11EdgeS000G008082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fe90f40ba9e379ee : q11EdgeS000G008082F01AtanP2 = N3.frac (311794871014322914794621035048227650625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G008082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F01AtanP2_exact : (q11EdgeS000G008082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G008082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G008082F01AtanP2 = N3.frac (311794871014322914794621035048227650625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fe90f40ba9e379ee
  have hBridge2 : q11EdgeS000G008082F01AtanP1 = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f889c4e608c5807f
  have hBridge3 : q11EdgeS000G008082F01AtanDown = N3.frac (4202108305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4202108305 : Int) * (4202108305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17657714206949973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F01AtanDown ^ 2) = (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) := pow_two q11EdgeS000G008082F01AtanDown
  have hBridge10 : (q11EdgeS000G008082F01AtanDown ^ 2) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17657714206949973025 : Int) * (17657714206949973025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (311794871014322914794621035048227650625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F01AtanP1 * (q11EdgeS000G008082F01AtanDown ^ 2)) = N3.frac (311794871014322914794621035048227650625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (311794871014322914794621035048227650625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (311794871014322914794621035048227650625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F01AtanP1 * (q11EdgeS000G008082F01AtanDown ^ 2)) = q11EdgeS000G008082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F01AtanDown ^ 2) 1 q11EdgeS000G008082F01AtanP1 q11EdgeS000G008082F01AtanP2 q11EdgeS000G008082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d4b8f6f36bac5063 : q11EdgeS000G008082F01AtanP3 = N3.frac (5505584723563744078837268580651776679956463120902874390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G008082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F01AtanP3_exact : (q11EdgeS000G008082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G008082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G008082F01AtanP3 = N3.frac (5505584723563744078837268580651776679956463120902874390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d4b8f6f36bac5063
  have hBridge2 : q11EdgeS000G008082F01AtanP2 = N3.frac (311794871014322914794621035048227650625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fe90f40ba9e379ee
  have hBridge3 : q11EdgeS000G008082F01AtanDown = N3.frac (4202108305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4202108305 : Int) * (4202108305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17657714206949973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F01AtanDown ^ 2) = (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) := pow_two q11EdgeS000G008082F01AtanDown
  have hBridge10 : (q11EdgeS000G008082F01AtanDown ^ 2) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (311794871014322914794621035048227650625 : Int) * (17657714206949973025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5505584723563744078837268580651776679956463120902874390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F01AtanP2 * (q11EdgeS000G008082F01AtanDown ^ 2)) = N3.frac (5505584723563744078837268580651776679956463120902874390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5505584723563744078837268580651776679956463120902874390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5505584723563744078837268580651776679956463120902874390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F01AtanP2 * (q11EdgeS000G008082F01AtanDown ^ 2)) = q11EdgeS000G008082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F01AtanDown ^ 2) 2 q11EdgeS000G008082F01AtanP2 q11EdgeS000G008082F01AtanP3 q11EdgeS000G008082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_aa27cd0c30a7593f : q11EdgeS000G008082F01AtanP4 = N3.frac (97216041590838263741670860121711212337105979075764478812837700034807062890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G008082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F01AtanP4_exact : (q11EdgeS000G008082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G008082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G008082F01AtanP4 = N3.frac (97216041590838263741670860121711212337105979075764478812837700034807062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aa27cd0c30a7593f
  have hBridge2 : q11EdgeS000G008082F01AtanP3 = N3.frac (5505584723563744078837268580651776679956463120902874390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d4b8f6f36bac5063
  have hBridge3 : q11EdgeS000G008082F01AtanDown = N3.frac (4202108305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4202108305 : Int) * (4202108305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17657714206949973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F01AtanDown ^ 2) = (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) := pow_two q11EdgeS000G008082F01AtanDown
  have hBridge10 : (q11EdgeS000G008082F01AtanDown ^ 2) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5505584723563744078837268580651776679956463120902874390625 : Int) * (17657714206949973025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (97216041590838263741670860121711212337105979075764478812837700034807062890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F01AtanP3 * (q11EdgeS000G008082F01AtanDown ^ 2)) = N3.frac (97216041590838263741670860121711212337105979075764478812837700034807062890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97216041590838263741670860121711212337105979075764478812837700034807062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (97216041590838263741670860121711212337105979075764478812837700034807062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F01AtanP3 * (q11EdgeS000G008082F01AtanDown ^ 2)) = q11EdgeS000G008082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F01AtanDown ^ 2) 3 q11EdgeS000G008082F01AtanP3 q11EdgeS000G008082F01AtanP4 q11EdgeS000G008082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_722ba18ea2cdfbea : q11EdgeS000G008082F01AtanP5 = N3.frac (1716613078741984266228250698639801848658572576213963074531820957202359207609032757544322275390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G008082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F01AtanP5_exact : (q11EdgeS000G008082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G008082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G008082F01AtanP5 = N3.frac (1716613078741984266228250698639801848658572576213963074531820957202359207609032757544322275390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_722ba18ea2cdfbea
  have hBridge2 : q11EdgeS000G008082F01AtanP4 = N3.frac (97216041590838263741670860121711212337105979075764478812837700034807062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aa27cd0c30a7593f
  have hBridge3 : q11EdgeS000G008082F01AtanDown = N3.frac (4202108305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4202108305 : Int) * (4202108305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17657714206949973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F01AtanDown ^ 2) = (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) := pow_two q11EdgeS000G008082F01AtanDown
  have hBridge10 : (q11EdgeS000G008082F01AtanDown ^ 2) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97216041590838263741670860121711212337105979075764478812837700034807062890625 : Int) * (17657714206949973025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1716613078741984266228250698639801848658572576213963074531820957202359207609032757544322275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F01AtanP4 * (q11EdgeS000G008082F01AtanDown ^ 2)) = N3.frac (1716613078741984266228250698639801848658572576213963074531820957202359207609032757544322275390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1716613078741984266228250698639801848658572576213963074531820957202359207609032757544322275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1716613078741984266228250698639801848658572576213963074531820957202359207609032757544322275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F01AtanP4 * (q11EdgeS000G008082F01AtanDown ^ 2)) = q11EdgeS000G008082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F01AtanDown ^ 2) 4 q11EdgeS000G008082F01AtanP4 q11EdgeS000G008082F01AtanP5 q11EdgeS000G008082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_76f2b372c209d527 : q11EdgeS000G008082F01AtanP6 = N3.frac (30311463148338468305574154387792710636728754970266089859127993264191910610384841730398688982815754665246465087890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G008082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F01AtanP6_exact : (q11EdgeS000G008082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G008082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G008082F01AtanP6 = N3.frac (30311463148338468305574154387792710636728754970266089859127993264191910610384841730398688982815754665246465087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_76f2b372c209d527
  have hBridge2 : q11EdgeS000G008082F01AtanP5 = N3.frac (1716613078741984266228250698639801848658572576213963074531820957202359207609032757544322275390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_722ba18ea2cdfbea
  have hBridge3 : q11EdgeS000G008082F01AtanDown = N3.frac (4202108305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4202108305 : Int) * (4202108305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17657714206949973025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F01AtanDown ^ 2) = (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanDown) := pow_two q11EdgeS000G008082F01AtanDown
  have hBridge10 : (q11EdgeS000G008082F01AtanDown ^ 2) = N3.frac (17657714206949973025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1716613078741984266228250698639801848658572576213963074531820957202359207609032757544322275390625 : Int) * (17657714206949973025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (30311463148338468305574154387792710636728754970266089859127993264191910610384841730398688982815754665246465087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F01AtanP5 * (q11EdgeS000G008082F01AtanDown ^ 2)) = N3.frac (30311463148338468305574154387792710636728754970266089859127993264191910610384841730398688982815754665246465087890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30311463148338468305574154387792710636728754970266089859127993264191910610384841730398688982815754665246465087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (30311463148338468305574154387792710636728754970266089859127993264191910610384841730398688982815754665246465087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F01AtanP5 * (q11EdgeS000G008082F01AtanDown ^ 2)) = q11EdgeS000G008082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F01AtanDown ^ 2) 5 q11EdgeS000G008082F01AtanP5 q11EdgeS000G008082F01AtanP6 q11EdgeS000G008082F01AtanP5_exact hBridge19
def q11EdgeS000G008082F01AtanSeries : QI := ⟨((118178815538524646125673274146945764792275090952925252180417100765957877987612414158820905323955860739535553201210327382641194164874680557476382550099801015995 : Rat) / (9009 * 2 ^ 520)), ((118178815566648478815470048159639111898212541852534688598363392036867315835537299271508262172106773034986498416465654803196968120299424457194447514262548117829 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G008082F01AtanShifted : QI := ⟨((118178815538524646125673274146945764792275090952925252180417100765957877987612414158820905323955860739535553201210327382641194164874680557476382550099801015995 : Rat) / (9009 * 2 ^ 520)), ((118178815566648478815470048159639111898212541852534688598363392036867315835537299271508262172106773034986498416465654803196968120299424457194447514262548117829 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G008082F01AtanPositive : QI := ⟨((4621004185577177007567520242281488131794763693118136687863265522948194989614221395578378192735539187041282728250368495735683827547026506318092731675933240816361302031145999307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4621004185579859105273781798841335487104404321136222178581525062344327175925086005141461245675547791160524566202224435375255201498818209687696760848724375194041384214238749749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G008082F01AtanValue : QI := ⟨((1722906738331 : Rat) / 1099511627776), ((1722906738333 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a4288eb9c7f33534 : q11EdgeS000G008082F01AtanSeries.lo = N3.frac (118178815538524646125673274146945764792275090952925252180417100765957877987612414158820905323955860739535553201210327382641194164874680557476382550099801015995) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_31f7339d95dcf13c : q11EdgeS000G008082F01AtanSeries.hi = N3.frac (118178815566648478815470048159639111898212541852534688598363392036867315835537299271508262172106773034986498416465654803196968120299424457194447514262548117829) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F01AtanSeries_exact : atser q11EdgeS000G008082F01AtanRatio = q11EdgeS000G008082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G008082F01AtanRatio q11EdgeS000G008082F01AtanDown q11EdgeS000G008082F01AtanUp q11EdgeS000G008082F01AtanH0 q11EdgeS000G008082F01AtanP6 q11EdgeS000G008082F01AtanSeries
    q11EdgeS000G008082F01AtanDown_exact q11EdgeS000G008082F01AtanUp_exact q11EdgeS000G008082F01AtanH0_exact q11EdgeS000G008082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F01AtanDown = N3.frac (4202108305) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G008082F01AtanUp = N3.frac (2101054153) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G008082F01AtanH0 = N3.frac (1789490453044747204410858913399750158901188992969320185370286621267756425453528657275274761476840053655395566543316328221793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5202946213c66612
  have hBridge7 : q11EdgeS000G008082F01AtanP6 = N3.frac (30311463148338468305574154387792710636728754970266089859127993264191910610384841730398688982815754665246465087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_76f2b372c209d527
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (4202108305 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4202108305 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G008082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (4202108305 : Int) * (1789490453044747204410858913399750158901188992969320185370286621267756425453528657275274761476840053655395566543316328221793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (7519632694457544764280402872180365927643755941730966961148620911459628904115386162291930746358723654621983318231849685062902247290865 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanH0) = N3.frac (7519632694457544764280402872180365927643755941730966961148620911459628904115386162291930746358723654621983318231849685062902247290865) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4202108305 : Int) * (30311463148338468305574154387792710636728754970266089859127993264191910610384841730398688982815754665246465087890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (127372051032334524617832431946295939985059739292865164256918020553444886689715762681418901935802084963674665817717750244140625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanP6) = N3.frac (127372051032334524617832431946295939985059739292865164256918020553444886689715762681418901935802084963674665817717750244140625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (127372051032334524617832431946295939985059739292865164256918020553444886689715762681418901935802084963674665817717750244140625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (127372051032334524617832431946295939985059739292865164256918020553444886689715762681418901935802084963674665817717750244140625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanP6) / (13 : Rat)) = N3.frac (127372051032334524617832431946295939985059739292865164256918020553444886689715762681418901935802084963674665817717750244140625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((7519632694457544764280402872180365927643755941730966961148620911459628904115386162291930746358723654621983318231849685062902247290865 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (127372051032334524617832431946295939985059739292865164256918020553444886689715762681418901935802084963674665817717750244140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (118178815538524646125673274146945764792275090952925252180417100765957877987612414158820905323955860739535553201210327382641194164874680557476382550099801015995 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanH0) - ((q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanP6) / (13 : Rat))) = N3.frac (118178815538524646125673274146945764792275090952925252180417100765957877987612414158820905323955860739535553201210327382641194164874680557476382550099801015995) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((7519632694457544764280402872180365927643755941730966961148620911459628904115386162291930746358723654621983318231849685062902247290865 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (127372051032334524617832431946295939985059739292865164256918020553444886689715762681418901935802084963674665817717750244140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (118178815538524646125673274147122302455005906604045567931094666938777170786272325276480993700442935352487499248286773980724215854634333644299739351938179922245 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanH0) + ((q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanP6) / (13 : Rat))) = N3.frac (118178815538524646125673274147122302455005906604045567931094666938777170786272325276480993700442935352487499248286773980724215854634333644299739351938179922245) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2101054153 : Int) * 1099511627776 - (4202108305 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G008082F01AtanUp - q11EdgeS000G008082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((118178815538524646125673274147122302455005906604045567931094666938777170786272325276480993700442935352487499248286773980724215854634333644299739351938179922245 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (118178815566648478815470048159639111898212541852534688598363392036867315835537299271508262172106773034986498416465654803196968120299424457194447514262548117829 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanH0) + ((q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G008082F01AtanUp - q11EdgeS000G008082F01AtanDown)) = N3.frac (118178815566648478815470048159639111898212541852534688598363392036867315835537299271508262172106773034986498416465654803196968120299424457194447514262548117829) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G008082F01AtanSeries.lo = N3.frac (118178815538524646125673274146945764792275090952925252180417100765957877987612414158820905323955860739535553201210327382641194164874680557476382550099801015995) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4288eb9c7f33534
  have hBridge52 : q11EdgeS000G008082F01AtanSeries.hi = N3.frac (118178815566648478815470048159639111898212541852534688598363392036867315835537299271508262172106773034986498416465654803196968120299424457194447514262548117829) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31f7339d95dcf13c
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (118178815538524646125673274146945764792275090952925252180417100765957877987612414158820905323955860739535553201210327382641194164874680557476382550099801015995 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (118178815538524646125673274146945764792275090952925252180417100765957877987612414158820905323955860739535553201210327382641194164874680557476382550099801015995 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanH0) - ((q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanP6) / (13 : Rat))) = q11EdgeS000G008082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (118178815566648478815470048159639111898212541852534688598363392036867315835537299271508262172106773034986498416465654803196968120299424457194447514262548117829 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (118178815566648478815470048159639111898212541852534688598363392036867315835537299271508262172106773034986498416465654803196968120299424457194447514262548117829 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanH0) + ((q11EdgeS000G008082F01AtanDown * q11EdgeS000G008082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G008082F01AtanUp - q11EdgeS000G008082F01AtanDown)) = q11EdgeS000G008082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e77905935b4ef060 : q11EdgeS000G008082F01AtanShifted.lo = N3.frac (118178815538524646125673274146945764792275090952925252180417100765957877987612414158820905323955860739535553201210327382641194164874680557476382550099801015995) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d966e0481b3aa25 : q11EdgeS000G008082F01AtanShifted.hi = N3.frac (118178815566648478815470048159639111898212541852534688598363392036867315835537299271508262172106773034986498416465654803196968120299424457194447514262548117829) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F01AtanShifted_exact : atanS q11EdgeS000G008082F01AtanReduced = q11EdgeS000G008082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G008082F01AtanReduced q11EdgeS000G008082F01AtanRatio q11EdgeS000G008082F01AtanIndex q11EdgeS000G008082F01AtanSeries q11EdgeS000G008082F01AtanShifted
    q11EdgeS000G008082F01AtanIndex_exact q11EdgeS000G008082F01AtanRatio_exact q11EdgeS000G008082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F01AtanSeries.lo = N3.frac (118178815538524646125673274146945764792275090952925252180417100765957877987612414158820905323955860739535553201210327382641194164874680557476382550099801015995) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4288eb9c7f33534
  have hBridge5 : q11EdgeS000G008082F01AtanSeries.hi = N3.frac (118178815566648478815470048159639111898212541852534688598363392036867315835537299271508262172106773034986498416465654803196968120299424457194447514262548117829) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31f7339d95dcf13c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (118178815538524646125673274146945764792275090952925252180417100765957877987612414158820905323955860739535553201210327382641194164874680557476382550099801015995 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (118178815538524646125673274146945764792275090952925252180417100765957877987612414158820905323955860739535553201210327382641194164874680557476382550099801015995 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G008082F01AtanSeries.lo) = N3.frac (118178815538524646125673274146945764792275090952925252180417100765957877987612414158820905323955860739535553201210327382641194164874680557476382550099801015995) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (118178815566648478815470048159639111898212541852534688598363392036867315835537299271508262172106773034986498416465654803196968120299424457194447514262548117829 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (118178815566648478815470048159639111898212541852534688598363392036867315835537299271508262172106773034986498416465654803196968120299424457194447514262548117829 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G008082F01AtanSeries.hi) = N3.frac (118178815566648478815470048159639111898212541852534688598363392036867315835537299271508262172106773034986498416465654803196968120299424457194447514262548117829) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G008082F01AtanShifted.lo = N3.frac (118178815538524646125673274146945764792275090952925252180417100765957877987612414158820905323955860739535553201210327382641194164874680557476382550099801015995) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e77905935b4ef060
  have hBridge17 : q11EdgeS000G008082F01AtanShifted.hi = N3.frac (118178815566648478815470048159639111898212541852534688598363392036867315835537299271508262172106773034986498416465654803196968120299424457194447514262548117829) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d966e0481b3aa25
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (118178815538524646125673274146945764792275090952925252180417100765957877987612414158820905323955860739535553201210327382641194164874680557476382550099801015995 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (118178815538524646125673274146945764792275090952925252180417100765957877987612414158820905323955860739535553201210327382641194164874680557476382550099801015995 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G008082F01AtanSeries.lo) = q11EdgeS000G008082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (118178815566648478815470048159639111898212541852534688598363392036867315835537299271508262172106773034986498416465654803196968120299424457194447514262548117829 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (118178815566648478815470048159639111898212541852534688598363392036867315835537299271508262172106773034986498416465654803196968120299424457194447514262548117829 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G008082F01AtanSeries.hi) = q11EdgeS000G008082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G008082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d8c0eaac77976ed1 : q11EdgeS000G008082F01AtanPositive.lo = N3.frac (4621004185577177007567520242281488131794763693118136687863265522948194989614221395578378192735539187041282728250368495735683827547026506318092731675933240816361302031145999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f72b59afeb9044ea : q11EdgeS000G008082F01AtanPositive.hi = N3.frac (4621004185579859105273781798841335487104404321136222178581525062344327175925086005141461245675547791160524566202224435375255201498818209687696760848724375194041384214238749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F01AtanPositive_exact : atanP q11EdgeS000G008082F01AtanMagnitude = q11EdgeS000G008082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G008082F01AtanMagnitude q11EdgeS000G008082F01AtanReduced q11EdgeS000G008082F01AtanShifted q11EdgeS000G008082F01AtanPositive
    q11EdgeS000G008082F01AtanReduced_exact q11EdgeS000G008082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F01AtanMagnitude = N3.frac (19532286859655810387629) (74648400950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt7 : (1 : Int) * 74648400950000000000 < (19532286859655810387629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19457638458705810387628 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G008082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G008082F01AtanShifted.lo = N3.frac (118178815538524646125673274146945764792275090952925252180417100765957877987612414158820905323955860739535553201210327382641194164874680557476382550099801015995) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e77905935b4ef060
  have hBridge24 : q11EdgeS000G008082F01AtanShifted.hi = N3.frac (118178815566648478815470048159639111898212541852534688598363392036867315835537299271508262172106773034986498416465654803196968120299424457194447514262548117829) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d966e0481b3aa25
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (118178815566648478815470048159639111898212541852534688598363392036867315835537299271508262172106773034986498416465654803196968120299424457194447514262548117829 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4621004185577177007567520242281488131794763693118136687863265522948194989614221395578378192735539187041282728250368495735683827547026506318092731675933240816361302031145999307 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082F01AtanShifted.hi) = N3.frac (4621004185577177007567520242281488131794763693118136687863265522948194989614221395578378192735539187041282728250368495735683827547026506318092731675933240816361302031145999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (118178815538524646125673274146945764792275090952925252180417100765957877987612414158820905323955860739535553201210327382641194164874680557476382550099801015995 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4621004185579859105273781798841335487104404321136222178581525062344327175925086005141461245675547791160524566202224435375255201498818209687696760848724375194041384214238749749 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082F01AtanShifted.lo) = N3.frac (4621004185579859105273781798841335487104404321136222178581525062344327175925086005141461245675547791160524566202224435375255201498818209687696760848724375194041384214238749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G008082F01AtanPositive.lo = N3.frac (4621004185577177007567520242281488131794763693118136687863265522948194989614221395578378192735539187041282728250368495735683827547026506318092731675933240816361302031145999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8c0eaac77976ed1
  have hBridge46 : q11EdgeS000G008082F01AtanPositive.hi = N3.frac (4621004185579859105273781798841335487104404321136222178581525062344327175925086005141461245675547791160524566202224435375255201498818209687696760848724375194041384214238749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f72b59afeb9044ea
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4621004185577177007567520242281488131794763693118136687863265522948194989614221395578378192735539187041282728250368495735683827547026506318092731675933240816361302031145999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4621004185577177007567520242281488131794763693118136687863265522948194989614221395578378192735539187041282728250368495735683827547026506318092731675933240816361302031145999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082F01AtanShifted.hi) = q11EdgeS000G008082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4621004185579859105273781798841335487104404321136222178581525062344327175925086005141461245675547791160524566202224435375255201498818209687696760848724375194041384214238749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4621004185579859105273781798841335487104404321136222178581525062344327175925086005141461245675547791160524566202224435375255201498818209687696760848724375194041384214238749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082F01AtanShifted.lo) = q11EdgeS000G008082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G008082F01AtanValue_exact : atanI q11EdgeS000G008082F01AtanArgument = q11EdgeS000G008082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G008082F01AtanArgument q11EdgeS000G008082F01AtanMagnitude q11EdgeS000G008082F01AtanPositive q11EdgeS000G008082F01AtanValue
    q11EdgeS000G008082F01AtanMagnitude_exact q11EdgeS000G008082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F01AtanArgument = N3.frac (19532286859655810387629) (74648400950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt7 : (0 : Int) * 74648400950000000000 ≤ (19532286859655810387629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19532286859655810387629 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G008082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082F01AtanPositive.lo = N3.frac (4621004185577177007567520242281488131794763693118136687863265522948194989614221395578378192735539187041282728250368495735683827547026506318092731675933240816361302031145999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8c0eaac77976ed1
  have hBridge10 : q11EdgeS000G008082F01AtanPositive.hi = N3.frac (4621004185579859105273781798841335487104404321136222178581525062344327175925086005141461245675547791160524566202224435375255201498818209687696760848724375194041384214238749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f72b59afeb9044ea
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1722906738331 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4621004185577177007567520242281488131794763693118136687863265522948194989614221395578378192735539187041282728250368495735683827547026506318092731675933240816361302031145999307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1386758717567038086156949516887497970096955677102072991890689445147695380569369086215771168811840708184659007926125323739319229177285533163053015867293579200112748749737951232 rfl
  have hInt13 : (4621004185577177007567520242281488131794763693118136687863265522948194989614221395578378192735539187041282728250368495735683827547026506318092731675933240816361302031145999307 : Int) * 1099511627776 < ((1722906738331 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1562238881086596124537933080984486106135017142178124076954807748370111556611602220278566857364566346992574805804393544232884597244902617438690654637975259199887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G008082F01AtanPositive.lo) = N3.frac (1722906738331) 1099511627776 := root129_rdn_cert (1722906738331 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1722906738333 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4621004185579859105273781798841335487104404321136222178581525062344327175925086005141461245675547791160524566202224435375255201498818209687696760848724375194041384214238749749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1386758733779323836191323317607117311613073524583161490126492500754339658044541474869875933228605702454563307554730572434416926360167658905080274226604664505878453218101428223 rfl
  have hInt17 : (4621004185579859105273781798841335487104404321136222178581525062344327175925086005141461245675547791160524566202224435375255201498818209687696760848724375194041384214238749749 : Int) * 1099511627776 ≤ (1722906738333 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1562238864874310374503559280264866764618899294697035578719004692763467279136429831624462092947801352722670506175788295537786900062020491696663396278664173894121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G008082F01AtanPositive.hi) = N3.frac (1722906738333) 1099511627776 := root129_rup_cert (1722906738333 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G008082F01AtanValue.lo = N3.frac (1722906738331) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G008082F01AtanValue.hi = N3.frac (1722906738333) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1722906738331 : Int) * 1099511627776 = (1722906738331 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G008082F01AtanPositive.lo) = q11EdgeS000G008082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1722906738333 : Int) * 1099511627776 = (1722906738333 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G008082F01AtanPositive.hi) = q11EdgeS000G008082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G008082F01 : EV := ⟨⟨((1583074594129 : Rat) / 1099511627776), ((791537297067 : Rat) / 549755813888)⟩, ⟨((749094919155 : Rat) / 549755813888), ((1498189838311 : Rat) / 1099511627776)⟩, ⟨((1722906738331 : Rat) / 1099511627776), ((1722906738333 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G008082F01AtU_exact : edge q11EdgeS000G008082F01U q11EdgeS000G008082Y = q11EdgeS000G008082F01 := by
  refine q11Edge082_exact q11EdgeS000G008082F01U q11EdgeS000G008082Y q11EdgeS000G008082F01LogArgument q11EdgeS000G008082F01AtanArgument q11EdgeS000G008082F01LogValue q11EdgeS000G008082F01AtanValue q11EdgeS000G008082F01
    q11EdgeS000G008082F01LogArgument_exact q11EdgeS000G008082F01AtanArgument_exact q11EdgeS000G008082F01LogValue_exact q11EdgeS000G008082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F01U = N3.frac (19532286859655810387629) (5000212520118395605000) := rfl
  have hBridge5 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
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
  have hInt17 : 0 < (5000212520118395605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000212520118395604999 rfl
  have hInt18 : (0 : Int) * 5000212520118395605000 ≤ (19532286859655810387629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19532286859655810387629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G008082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000042504023679121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000042504023679120 rfl
  have hInt22 : (0 : Int) * 1000042504023679121 ≤ (14929680190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14929680190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G008082F01LogValue.lo = N3.frac (749094919155) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G008082F01LogValue.hi = N3.frac (1498189838311) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749094919155 : Int) * (549755813888 : Int) = (749094919155 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F01LogValue.lo) = N3.frac (749094919155) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1498189838311 : Int) * (1099511627776 : Int) = (1498189838311 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F01LogValue.hi) = N3.frac (1498189838311) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G008082F01AtanValue.lo = N3.frac (1722906738331) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G008082F01AtanValue.hi = N3.frac (1722906738333) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749094919155 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (199339105267 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F01LogValue.lo) - (1 : Rat)) = N3.frac (199339105267) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748895903610656149947537162240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19532286859655810387629 : Int) * (199339105267 : Int) * (2748895903610656149947537162240000 : Int) = (3893548586422170442247769305541943 : Int) * 5000212520118395605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F01LogValue.lo) - (1 : Rat))) = N3.frac (3893548586422170442247769305541943) (2748895903610656149947537162240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14929680190000000 : Int) * (1722906738331 : Int) * (8590299698783300468586053632 : Int) = (200956614066233159085078125 : Int) * 1000042504023679121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G008082Y * q11EdgeS000G008082F01AtanValue.lo) = N3.frac (200956614066233159085078125) (8590299698783300468586053632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748895903610656149947537162240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748895903610656149947537162240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3893548586422170442247769305541943 : Int) * 8590299698783300468586053632 + (200956614066233159085078125 : Int) * 2748895903610656149947537162240000) * (2748895903610656149947537162240000 : Int) = (3957854702923365053154994305541943 : Int) * 2748895903610656149947537162240000 * 8590299698783300468586053632 := rfl
  have hBridge57 : ((q11EdgeS000G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F01AtanValue.lo)) = N3.frac (3957854702923365053154994305541943) (2748895903610656149947537162240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1498189838311 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398678210535 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F01LogValue.hi) - (1 : Rat)) = N3.frac (398678210535) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1099558361444262459979014864896000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19532286859655810387629 : Int) * (398678210535 : Int) * (1099558361444262459979014864896000 : Int) = (1557419434572774634271038884294303 : Int) * 5000212520118395605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F01LogValue.hi) - (1 : Rat))) = N3.frac (1557419434572774634271038884294303) (1099558361444262459979014864896000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14929680190000000 : Int) * (1722906738333 : Int) * (8590299698783300468586053632 : Int) = (200956614066466435338046875 : Int) * 1000042504023679121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G008082Y * q11EdgeS000G008082F01AtanValue.hi) = N3.frac (200956614066466435338046875) (8590299698783300468586053632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1099558361444262459979014864896000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1099558361444262459979014864896000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1557419434572774634271038884294303 : Int) * 8590299698783300468586053632 + (200956614066466435338046875 : Int) * 1099558361444262459979014864896000) * (1099558361444262459979014864896000 : Int) = (1583141881173282337994308884294303 : Int) * 1099558361444262459979014864896000 * 8590299698783300468586053632 := rfl
  have hBridge77 : ((q11EdgeS000G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F01AtanValue.hi)) = N3.frac (1583141881173282337994308884294303) (1099558361444262459979014864896000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748895903610656149947537162240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1583074594129 : Int) * 2748895903610656149947537162240000 ≤ (3957854702923365053154994305541943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 855825160345395554200021282848768 rfl
  have hInt80 : (3957854702923365053154994305541943 : Int) * 1099511627776 < ((1583074594129 : Int)+1) * 2748895903610656149947537162240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1893070743265260595747515879391231 rfl
  have hBridge81 : (rdn ((q11EdgeS000G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F01AtanValue.lo))) = N3.frac (1583074594129) 1099511627776 := root129_rdn_cert (1583074594129 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1099558361444262459979014864896000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1583074594134 : Int)-1) * 1099558361444262459979014864896000 < (1583141881173282337994308884294303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272122636146459452158503318192127 rfl
  have hInt84 : (1583141881173282337994308884294303 : Int) * 1099511627776 ≤ (1583074594134 : Int) * 1099558361444262459979014864896000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 827435725297803007820511546703872 rfl
  have hBridge85 : (rup ((q11EdgeS000G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F01AtanValue.hi))) = N3.frac (1583074594134) 1099511627776 := root129_rup_cert (1583074594134 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G008082F01.g.lo = N3.frac (1583074594129) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1583074594129 : Int) * 1099511627776 = (1583074594129 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F01AtanValue.lo))) = q11EdgeS000G008082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G008082F01.g.hi = N3.frac (791537297067) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1583074594134 : Int) * 549755813888 = (791537297067 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F01AtanValue.hi))) = q11EdgeS000G008082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G008082F01.l.lo = N3.frac (749094919155) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749094919155 : Int) * 549755813888 = (749094919155 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F01LogValue.lo) = q11EdgeS000G008082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G008082F01.l.hi = N3.frac (1498189838311) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1498189838311 : Int) * 1099511627776 = (1498189838311 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F01LogValue.hi) = q11EdgeS000G008082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G008082F01.a.lo = N3.frac (1722906738331) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1722906738331 : Int) * 1099511627776 = (1722906738331 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G008082F01AtanValue.lo = q11EdgeS000G008082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G008082F01.a.hi = N3.frac (1722906738333) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1722906738333 : Int) * 1099511627776 = (1722906738333 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G008082F01AtanValue.hi = q11EdgeS000G008082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G008082F01_exact : edge (q11EdgeS000G008082X + frequencyEdge 1) q11EdgeS000G008082Y = q11EdgeS000G008082F01 := by
  rw [q11EdgeS000G008082F01U_exact]
  exact q11EdgeS000G008082F01AtU_exact

end Li2Lean.P0.Q11Data
end
