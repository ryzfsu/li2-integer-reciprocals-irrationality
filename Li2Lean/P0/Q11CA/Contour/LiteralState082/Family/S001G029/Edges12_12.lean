/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G029.Coordinates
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
def q11EdgeS001G029082F03U : Rat := ((73949206957872529989 : Rat) / 12535586291083805000)
def q11EdgeS001G029082F03LogArgument : Rat := ((5470817935561670273821511175527704340121 : Rat) / 157140923661208226299241533278025000000)
def q11EdgeS001G029082F03AtanArgument : Rat := ((24649735652624176663 : Rat) / 509108792500000000)
theorem q11EdgeS001G029082F03U_exact : q11EdgeS001G029082X + frequencyEdge 3 = q11EdgeS001G029082F03U := by
  have hBridge1 : q11EdgeS001G029082X = N3.frac (30074654939079212489) (12535586291083805000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30074654939079212489 : Int) * 2 + (7 : Int) * 12535586291083805000) * (12535586291083805000 : Int) = (73949206957872529989 : Int) * 12535586291083805000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G029082X + frequencyEdge 3) = N3.frac (73949206957872529989) (12535586291083805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G029082F03U = N3.frac (73949206957872529989) (12535586291083805000) := rfl
  have hInt9 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73949206957872529989 : Int) * 12535586291083805000 = (73949206957872529989 : Int) * 12535586291083805000 := rfl
  have hBridge12 : (q11EdgeS001G029082X + frequencyEdge 3) = q11EdgeS001G029082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G029082F03LogArgument_exact : q11EdgeS001G029082F03U ^ 2 + q11EdgeS001G029082Y ^ 2 = q11EdgeS001G029082F03LogArgument := by
  have hBridge1 : q11EdgeS001G029082F03U = N3.frac (73949206957872529989) (12535586291083805000) := rfl
  have hInt2 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73949206957872529989 : Int) * (73949206957872529989 : Int) * (157140923661208226299241533278025000000 : Int) = (5468485209698263001315261175527704340121 : Int) * 12535586291083805000 * 12535586291083805000 := rfl
  have hBridge6 : (q11EdgeS001G029082F03U * q11EdgeS001G029082F03U) = N3.frac (5468485209698263001315261175527704340121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F03U ^ 2) = (q11EdgeS001G029082F03U * q11EdgeS001G029082F03U) := pow_two q11EdgeS001G029082F03U
  have hBridge8 : (q11EdgeS001G029082F03U ^ 2) = N3.frac (5468485209698263001315261175527704340121) (157140923661208226299241533278025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt10 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6285636946448329051969661331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (305465275500000 : Int) * (305465275500000 : Int) * (6285636946448329051969661331121 : Int) = (93309034536290900250000000000 : Int) * 2507117258216761 * 2507117258216761 := rfl
  have hBridge14 : (q11EdgeS001G029082Y * q11EdgeS001G029082Y) = N3.frac (93309034536290900250000000000) (6285636946448329051969661331121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G029082Y ^ 2) = (q11EdgeS001G029082Y * q11EdgeS001G029082Y) := pow_two q11EdgeS001G029082Y
  have hBridge16 : (q11EdgeS001G029082Y ^ 2) = N3.frac (93309034536290900250000000000) (6285636946448329051969661331121) := hBridge15.trans hBridge14
  have hInt17 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6285636946448329051969661331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5468485209698263001315261175527704340121 : Int) * 6285636946448329051969661331121 + (93309034536290900250000000000 : Int) * 157140923661208226299241533278025000000) * (157140923661208226299241533278025000000 : Int) = (5470817935561670273821511175527704340121 : Int) * 157140923661208226299241533278025000000 * 6285636946448329051969661331121 := rfl
  have hBridge21 : ((q11EdgeS001G029082F03U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = N3.frac (5470817935561670273821511175527704340121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G029082F03LogArgument = N3.frac (5470817935561670273821511175527704340121) (157140923661208226299241533278025000000) := rfl
  have hInt23 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5470817935561670273821511175527704340121 : Int) * 157140923661208226299241533278025000000 = (5470817935561670273821511175527704340121 : Int) * 157140923661208226299241533278025000000 := rfl
  have hBridge26 : ((q11EdgeS001G029082F03U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = q11EdgeS001G029082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G029082F03AtanArgument_exact : q11EdgeS001G029082F03U / q11EdgeS001G029082Y = q11EdgeS001G029082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G029082F03U = N3.frac (73949206957872529989) (12535586291083805000) := rfl
  have hBridge2 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (509108792500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305465275500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (73949206957872529989 : Int) * 2507117258216761 * (509108792500000000 : Int) = (24649735652624176663 : Int) * 12535586291083805000 * (305465275500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G029082F03U / q11EdgeS001G029082Y) = N3.frac (24649735652624176663) (509108792500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G029082F03AtanArgument = N3.frac (24649735652624176663) (509108792500000000) := rfl
  have hInt10 : (509108792500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (509108792500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24649735652624176663 : Int) * 509108792500000000 = (24649735652624176663 : Int) * 509108792500000000 := rfl
  have hBridge13 : (q11EdgeS001G029082F03U / q11EdgeS001G029082Y) = q11EdgeS001G029082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G029082F03LogK : Int := 5
def q11EdgeS001G029082F03LogDown : Rat := ((598112409375 : Rat) / 549755813888)
def q11EdgeS001G029082F03LogUp : Rat := ((1196224818751 : Rat) / 1099511627776)
def q11EdgeS001G029082F03LogY : Rat := ((48356595487 : Rat) / 1147868223263)
theorem q11EdgeS001G029082F03LogK_exact : logRed q11EdgeS001G029082F03LogArgument = q11EdgeS001G029082F03LogK := by
  have hBridge1 : q11EdgeS001G029082F03LogArgument = N3.frac (5470817935561670273821511175527704340121) (157140923661208226299241533278025000000) := rfl
  have hInt2 : (157140923661208226299241533278025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (18921744523797848703561938712430706281 : Int) * 5470817935561670273821511175527704340121 + (-658755319117825534922160991029709257563 : Int) * 157140923661208226299241533278025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G029082F03LogArgument.num = (5470817935561670273821511175527704340121 : Int) ∧ q11EdgeS001G029082F03LogArgument.den = (157140923661208226299241533278025000000 : Nat) := N3.canonical hInt2 (18921744523797848703561938712430706281) (-658755319117825534922160991029709257563) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 5470817935561670273821511175527704340121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5470817935561670273821511175527704340121 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5470817935561670273821511175527704340121 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 157140923661208226299241533278025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (157140923661208226299241533278025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 157140923661208226299241533278025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10057019114317326483151458129793600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5470817935561670273821511175527704340121 : Int) * 1 * (10057019114317326483151458129793600000000 : Int) = (5470817935561670273821511175527704340121 : Int) * 157140923661208226299241533278025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS001G029082F03LogArgument / pow2z (6 : Int)) = N3.frac (5470817935561670273821511175527704340121) (10057019114317326483151458129793600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10057019114317326483151458129793600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10057019114317326483151458129793599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5470817935561670273821511175527704340121 : Int) * 3 ≤ (4 : Int) * 10057019114317326483151458129793600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23815622650584295111141298992591286979637 rfl
  have hBridge42 : (q11EdgeS001G029082F03LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (10057019114317326483151458129793600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10057019114317326483151458129793599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (5470817935561670273821511175527704340121 : Int) * 3 < (2 : Int) * 10057019114317326483151458129793600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3701584421949642144838382733004086979636 rfl
  have hBridge46 : (q11EdgeS001G029082F03LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 126 = 6 := rfl
  have he : (Nat.log2 q11EdgeS001G029082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G029082F03LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5470817935561670273821511175527704340121 : Int) - (Nat.log2 157140923661208226299241533278025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS001G029082F03LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS001G029082F03LogDown_exact : rdn (q11EdgeS001G029082F03LogArgument / pow2z q11EdgeS001G029082F03LogK) = q11EdgeS001G029082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G029082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G029082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F03LogArgument = N3.frac (5470817935561670273821511175527704340121) (157140923661208226299241533278025000000) := rfl
  have hInt10 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5028509557158663241575729064896800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5470817935561670273821511175527704340121 : Int) * 1 * (5028509557158663241575729064896800000000 : Int) = (5470817935561670273821511175527704340121 : Int) * 157140923661208226299241533278025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F03LogArgument / pow2z q11EdgeS001G029082F03LogK) = N3.frac (5470817935561670273821511175527704340121) (5028509557158663241575729064896800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5028509557158663241575729064896800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1196224818750 : Int) * 5028509557158663241575729064896800000000 ≤ (5470817935561670273821511175527704340121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 783258456667427633359887335900654800896 rfl
  have hInt18 : (5470817935561670273821511175527704340121 : Int) * 1099511627776 < ((1196224818750 : Int)+1) * 5028509557158663241575729064896800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4245251100491235608215841728996145199103 rfl
  have hBridge19 : (rdn (q11EdgeS001G029082F03LogArgument / pow2z q11EdgeS001G029082F03LogK)) = N3.frac (1196224818750) 1099511627776 := root129_rdn_cert (1196224818750 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082F03LogDown = N3.frac (598112409375) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196224818750 : Int) * 549755813888 = (598112409375 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G029082F03LogArgument / pow2z q11EdgeS001G029082F03LogK)) = q11EdgeS001G029082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082F03LogUp_exact : rup (q11EdgeS001G029082F03LogArgument / pow2z q11EdgeS001G029082F03LogK) = q11EdgeS001G029082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G029082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G029082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F03LogArgument = N3.frac (5470817935561670273821511175527704340121) (157140923661208226299241533278025000000) := rfl
  have hInt10 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5028509557158663241575729064896800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5470817935561670273821511175527704340121 : Int) * 1 * (5028509557158663241575729064896800000000 : Int) = (5470817935561670273821511175527704340121 : Int) * 157140923661208226299241533278025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F03LogArgument / pow2z q11EdgeS001G029082F03LogK) = N3.frac (5470817935561670273821511175527704340121) (5028509557158663241575729064896800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5028509557158663241575729064896800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1196224818751 : Int)-1) * 5028509557158663241575729064896800000000 < (5470817935561670273821511175527704340121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 783258456667427633359887335900654800895 rfl
  have hInt18 : (5470817935561670273821511175527704340121 : Int) * 1099511627776 ≤ (1196224818751 : Int) * 5028509557158663241575729064896800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4245251100491235608215841728996145199104 rfl
  have hBridge19 : (rup (q11EdgeS001G029082F03LogArgument / pow2z q11EdgeS001G029082F03LogK)) = N3.frac (1196224818751) 1099511627776 := root129_rup_cert (1196224818751 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082F03LogUp = N3.frac (1196224818751) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196224818751 : Int) * 1099511627776 = (1196224818751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G029082F03LogArgument / pow2z q11EdgeS001G029082F03LogK)) = q11EdgeS001G029082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082F03LogY_exact : logCoordinate q11EdgeS001G029082F03LogDown = q11EdgeS001G029082F03LogY := by
  have hBridge1 : q11EdgeS001G029082F03LogDown = N3.frac (598112409375) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((598112409375 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (48356595487 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G029082F03LogDown - (1 : Rat)) = N3.frac (48356595487) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((598112409375 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1147868223263 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G029082F03LogDown + (1 : Rat)) = N3.frac (1147868223263) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48356595487 : Int) * 549755813888 * (1147868223263 : Int) = (48356595487 : Int) * 549755813888 * (1147868223263 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G029082F03LogDown - (1 : Rat)) / (q11EdgeS001G029082F03LogDown + (1 : Rat))) = N3.frac (48356595487) (1147868223263) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G029082F03LogDown = ((q11EdgeS001G029082F03LogDown - (1 : Rat)) / (q11EdgeS001G029082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G029082F03LogDown = N3.frac (48356595487) (1147868223263) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G029082F03LogY = N3.frac (48356595487) (1147868223263) := rfl
  have hInt23 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48356595487 : Int) * 1147868223263 = (48356595487 : Int) * 1147868223263 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G029082F03LogDown = q11EdgeS001G029082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G029082F03LogH0 : Rat := ((13768311590340921150047335523183526046493743793800360589029594648900637862798212932398282156196947447643459250641298255133292 : Rat) / 13760162812578948702349835986532631701545612309144078350457965999131729433999550206268437880853449256927346008920032940531785)
def q11EdgeS001G029082F03LogH1 : Rat := ((3484825528194630343915986502282164800186930372603905967910151485584118226499236538558768024250700003 : Rat) / 10443342126917713801546518745612761594607098835146410491256353982932846057451464615075290461972528265)
def q11EdgeS001G029082F03LogH2 : Rat := ((1587217267468453173655269901103431212077751080219162495675675122417464983392 : Rat) / 7926025023494135992298945381855883816171965906066669192697436015165465258185)
def q11EdgeS001G029082F03LogH3 : Rat := ((172108870160936872689164469716613507905642933620079 : Rat) / 1203099006229659859282438741860409779388170336670773)
def q11EdgeS001G029082F03LogH4 : Rat := ((14514661280690360696943380 : Rat) / 130442544339718685022349731)
def q11EdgeS001G029082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082F03LogP1 : Rat := ((2338360327093348767169 : Rat) / 1317601457976956414367169)
def q11EdgeS001G029082F03LogP2 : Rat := ((5467929019324113036453413400857972172274561 : Rat) / 1736073602063001239945799050303621615278745074561)
def q11EdgeS001G029082F03LogP3 : Rat := ((12785988290149946711827671809883757186388838102888586151930687809 : Rat) / 2287453109233516880894356531560139629486858847349688078700558734535487809)
def q11EdgeS001G029082F03LogP4 : Rat := ((29898247760366756516024697212708622760584987097967756142763297121432328979108367742721 : Rat) / 3013951551780003983130308440292283288486897210720464788241372000846420218600711288622017449342721)
def q11EdgeS001G029082F03LogP5 : Rat := ((69912876412449190975684443774447426751724013635611165280293303201710840047226773360965527915401892723526849 : Rat) / 3971186958897243492741655407368724877790941503360484372426541413890831005483275672804743977158282613831845890020211526849)
def q11EdgeS001G029082F03LogP6 : Rat := ((163481496555851557903127716534661582145786076730198050207894543005429583076884320649534213922602700863815184433830046115821220481 : Rat) / 5232441726942083711466087231006025126402610972856938402795391555049639036442295846614023808544776735223307231847028895977246283377694805587620481)
theorem q11EdgeS001G029082F03LogH6_exact : hsum (q11EdgeS001G029082F03LogY ^ 2) 6 0 = q11EdgeS001G029082F03LogH6 := by
  have hBridge1 : q11EdgeS001G029082F03LogY = N3.frac (48356595487) (1147868223263) := rfl
  have hInt2 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48356595487 : Int) * (48356595487 : Int) * (1317601457976956414367169 : Int) = (2338360327093348767169 : Int) * 1147868223263 * 1147868223263 := rfl
  have hBridge6 : (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) = N3.frac (2338360327093348767169) (1317601457976956414367169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F03LogY ^ 2) = (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) := pow_two q11EdgeS001G029082F03LogY
  have hBridge8 : (q11EdgeS001G029082F03LogY ^ 2) = N3.frac (2338360327093348767169) (1317601457976956414367169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G029082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G029082F03LogH5_exact : hsum (q11EdgeS001G029082F03LogY ^ 2) 5 1 = q11EdgeS001G029082F03LogH5 := by
  have hBridge1 : q11EdgeS001G029082F03LogY = N3.frac (48356595487) (1147868223263) := rfl
  have hInt2 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48356595487 : Int) * (48356595487 : Int) * (1317601457976956414367169 : Int) = (2338360327093348767169 : Int) * 1147868223263 * 1147868223263 := rfl
  have hBridge6 : (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) = N3.frac (2338360327093348767169) (1317601457976956414367169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F03LogY ^ 2) = (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) := pow_two q11EdgeS001G029082F03LogY
  have hBridge8 : (q11EdgeS001G029082F03LogY ^ 2) = N3.frac (2338360327093348767169) (1317601457976956414367169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2338360327093348767169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1317601457976956414367169 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G029082F03LogY ^ 2) * q11EdgeS001G029082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082F03LogY ^ 2) * q11EdgeS001G029082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082F03LogY ^ 2) * q11EdgeS001G029082F03LogH6)) = q11EdgeS001G029082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F03LogY ^ 2) 5 0 q11EdgeS001G029082F03LogH6 q11EdgeS001G029082F03LogH5 q11EdgeS001G029082F03LogH6_exact hBridge32
theorem q11EdgeS001G029082F03LogH4_exact : hsum (q11EdgeS001G029082F03LogY ^ 2) 4 2 = q11EdgeS001G029082F03LogH4 := by
  have hBridge1 : q11EdgeS001G029082F03LogY = N3.frac (48356595487) (1147868223263) := rfl
  have hInt2 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48356595487 : Int) * (48356595487 : Int) * (1317601457976956414367169 : Int) = (2338360327093348767169 : Int) * 1147868223263 * 1147868223263 := rfl
  have hBridge6 : (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) = N3.frac (2338360327093348767169) (1317601457976956414367169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F03LogY ^ 2) = (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) := pow_two q11EdgeS001G029082F03LogY
  have hBridge8 : (q11EdgeS001G029082F03LogY ^ 2) = N3.frac (2338360327093348767169) (1317601457976956414367169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F03LogH4 = N3.frac (14514661280690360696943380) (130442544339718685022349731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14493616037746520558038859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2338360327093348767169 : Int) * (1 : Int) * (14493616037746520558038859 : Int) = (2338360327093348767169 : Int) * 1317601457976956414367169 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G029082F03LogY ^ 2) * q11EdgeS001G029082F03LogH5) = N3.frac (2338360327093348767169) (14493616037746520558038859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14493616037746520558038859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130442544339718685022349731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14493616037746520558038859 + (2338360327093348767169 : Int) * 9) * (130442544339718685022349731 : Int) = (14514661280690360696943380 : Int) * 9 * 14493616037746520558038859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082F03LogY ^ 2) * q11EdgeS001G029082F03LogH5)) = N3.frac (14514661280690360696943380) (130442544339718685022349731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130442544339718685022349731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130442544339718685022349731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14514661280690360696943380 : Int) * 130442544339718685022349731 = (14514661280690360696943380 : Int) * 130442544339718685022349731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082F03LogY ^ 2) * q11EdgeS001G029082F03LogH5)) = q11EdgeS001G029082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F03LogY ^ 2) 4 1 q11EdgeS001G029082F03LogH5 q11EdgeS001G029082F03LogH4 q11EdgeS001G029082F03LogH5_exact hBridge32
theorem q11EdgeS001G029082F03LogH3_exact : hsum (q11EdgeS001G029082F03LogY ^ 2) 3 3 = q11EdgeS001G029082F03LogH3 := by
  have hBridge1 : q11EdgeS001G029082F03LogY = N3.frac (48356595487) (1147868223263) := rfl
  have hInt2 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48356595487 : Int) * (48356595487 : Int) * (1317601457976956414367169 : Int) = (2338360327093348767169 : Int) * 1147868223263 * 1147868223263 := rfl
  have hBridge6 : (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) = N3.frac (2338360327093348767169) (1317601457976956414367169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F03LogY ^ 2) = (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) := pow_two q11EdgeS001G029082F03LogY
  have hBridge8 : (q11EdgeS001G029082F03LogY ^ 2) = N3.frac (2338360327093348767169) (1317601457976956414367169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F03LogH3 = N3.frac (172108870160936872689164469716613507905642933620079) (1203099006229659859282438741860409779388170336670773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F03LogH4 = N3.frac (14514661280690360696943380) (130442544339718685022349731) := rfl
  have hInt19 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130442544339718685022349731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (171871286604237122754634105980058539912595762381539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2338360327093348767169 : Int) * (14514661280690360696943380 : Int) * (171871286604237122754634105980058539912595762381539 : Int) = (33940508099964276361480533793566856149595891220 : Int) * 1317601457976956414367169 * 130442544339718685022349731 := rfl
  have hBridge23 : ((q11EdgeS001G029082F03LogY ^ 2) * q11EdgeS001G029082F03LogH4) = N3.frac (33940508099964276361480533793566856149595891220) (171871286604237122754634105980058539912595762381539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (171871286604237122754634105980058539912595762381539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1203099006229659859282438741860409779388170336670773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 171871286604237122754634105980058539912595762381539 + (33940508099964276361480533793566856149595891220 : Int) * 7) * (1203099006229659859282438741860409779388170336670773 : Int) = (172108870160936872689164469716613507905642933620079 : Int) * 7 * 171871286604237122754634105980058539912595762381539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082F03LogY ^ 2) * q11EdgeS001G029082F03LogH4)) = N3.frac (172108870160936872689164469716613507905642933620079) (1203099006229659859282438741860409779388170336670773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1203099006229659859282438741860409779388170336670773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1203099006229659859282438741860409779388170336670773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172108870160936872689164469716613507905642933620079 : Int) * 1203099006229659859282438741860409779388170336670773 = (172108870160936872689164469716613507905642933620079 : Int) * 1203099006229659859282438741860409779388170336670773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082F03LogY ^ 2) * q11EdgeS001G029082F03LogH4)) = q11EdgeS001G029082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F03LogY ^ 2) 3 2 q11EdgeS001G029082F03LogH4 q11EdgeS001G029082F03LogH3 q11EdgeS001G029082F03LogH4_exact hBridge32
theorem q11EdgeS001G029082F03LogH2_exact : hsum (q11EdgeS001G029082F03LogY ^ 2) 2 4 = q11EdgeS001G029082F03LogH2 := by
  have hBridge1 : q11EdgeS001G029082F03LogY = N3.frac (48356595487) (1147868223263) := rfl
  have hInt2 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48356595487 : Int) * (48356595487 : Int) * (1317601457976956414367169 : Int) = (2338360327093348767169 : Int) * 1147868223263 * 1147868223263 := rfl
  have hBridge6 : (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) = N3.frac (2338360327093348767169) (1317601457976956414367169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F03LogY ^ 2) = (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) := pow_two q11EdgeS001G029082F03LogY
  have hBridge8 : (q11EdgeS001G029082F03LogY ^ 2) = N3.frac (2338360327093348767169) (1317601457976956414367169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F03LogH2 = N3.frac (1587217267468453173655269901103431212077751080219162495675675122417464983392) (7926025023494135992298945381855883816171965906066669192697436015165465258185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F03LogH3 = N3.frac (172108870160936872689164469716613507905642933620079) (1203099006229659859282438741860409779388170336670773) := rfl
  have hInt19 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1203099006229659859282438741860409779388170336670773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1585205004698827198459789076371176763234393181213333838539487203033093051637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2338360327093348767169 : Int) * (172108870160936872689164469716613507905642933620079 : Int) * (1585205004698827198459789076371176763234393181213333838539487203033093051637 : Int) = (402452553925195039096164946450889768671579801165731427237583876874386351 : Int) * 1317601457976956414367169 * 1203099006229659859282438741860409779388170336670773 := rfl
  have hBridge23 : ((q11EdgeS001G029082F03LogY ^ 2) * q11EdgeS001G029082F03LogH3) = N3.frac (402452553925195039096164946450889768671579801165731427237583876874386351) (1585205004698827198459789076371176763234393181213333838539487203033093051637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1585205004698827198459789076371176763234393181213333838539487203033093051637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7926025023494135992298945381855883816171965906066669192697436015165465258185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1585205004698827198459789076371176763234393181213333838539487203033093051637 + (402452553925195039096164946450889768671579801165731427237583876874386351 : Int) * 5) * (7926025023494135992298945381855883816171965906066669192697436015165465258185 : Int) = (1587217267468453173655269901103431212077751080219162495675675122417464983392 : Int) * 5 * 1585205004698827198459789076371176763234393181213333838539487203033093051637 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082F03LogY ^ 2) * q11EdgeS001G029082F03LogH3)) = N3.frac (1587217267468453173655269901103431212077751080219162495675675122417464983392) (7926025023494135992298945381855883816171965906066669192697436015165465258185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7926025023494135992298945381855883816171965906066669192697436015165465258185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7926025023494135992298945381855883816171965906066669192697436015165465258185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1587217267468453173655269901103431212077751080219162495675675122417464983392 : Int) * 7926025023494135992298945381855883816171965906066669192697436015165465258185 = (1587217267468453173655269901103431212077751080219162495675675122417464983392 : Int) * 7926025023494135992298945381855883816171965906066669192697436015165465258185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082F03LogY ^ 2) * q11EdgeS001G029082F03LogH3)) = q11EdgeS001G029082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F03LogY ^ 2) 2 3 q11EdgeS001G029082F03LogH3 q11EdgeS001G029082F03LogH2 q11EdgeS001G029082F03LogH3_exact hBridge32
theorem q11EdgeS001G029082F03LogH1_exact : hsum (q11EdgeS001G029082F03LogY ^ 2) 1 5 = q11EdgeS001G029082F03LogH1 := by
  have hBridge1 : q11EdgeS001G029082F03LogY = N3.frac (48356595487) (1147868223263) := rfl
  have hInt2 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48356595487 : Int) * (48356595487 : Int) * (1317601457976956414367169 : Int) = (2338360327093348767169 : Int) * 1147868223263 * 1147868223263 := rfl
  have hBridge6 : (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) = N3.frac (2338360327093348767169) (1317601457976956414367169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F03LogY ^ 2) = (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) := pow_two q11EdgeS001G029082F03LogY
  have hBridge8 : (q11EdgeS001G029082F03LogY ^ 2) = N3.frac (2338360327093348767169) (1317601457976956414367169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F03LogH1 = N3.frac (3484825528194630343915986502282164800186930372603905967910151485584118226499236538558768024250700003) (10443342126917713801546518745612761594607098835146410491256353982932846057451464615075290461972528265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F03LogH2 = N3.frac (1587217267468453173655269901103431212077751080219162495675675122417464983392) (7926025023494135992298945381855883816171965906066669192697436015165465258185) := rfl
  have hInt19 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7926025023494135992298945381855883816171965906066669192697436015165465258185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10443342126917713801546518745612761594607098835146410491256353982932846057451464615075290461972528265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2338360327093348767169 : Int) * (1587217267468453173655269901103431212077751080219162495675675122417464983392 : Int) * (10443342126917713801546518745612761594607098835146410491256353982932846057451464615075290461972528265 : Int) = (3711485888725743400480253744577601984564094221769137491366824606502874015415000200337870259857248 : Int) * 1317601457976956414367169 * 7926025023494135992298945381855883816171965906066669192697436015165465258185 := rfl
  have hBridge23 : ((q11EdgeS001G029082F03LogY ^ 2) * q11EdgeS001G029082F03LogH2) = N3.frac (3711485888725743400480253744577601984564094221769137491366824606502874015415000200337870259857248) (10443342126917713801546518745612761594607098835146410491256353982932846057451464615075290461972528265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10443342126917713801546518745612761594607098835146410491256353982932846057451464615075290461972528265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10443342126917713801546518745612761594607098835146410491256353982932846057451464615075290461972528265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10443342126917713801546518745612761594607098835146410491256353982932846057451464615075290461972528265 + (3711485888725743400480253744577601984564094221769137491366824606502874015415000200337870259857248 : Int) * 3) * (10443342126917713801546518745612761594607098835146410491256353982932846057451464615075290461972528265 : Int) = (3484825528194630343915986502282164800186930372603905967910151485584118226499236538558768024250700003 : Int) * 3 * 10443342126917713801546518745612761594607098835146410491256353982932846057451464615075290461972528265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082F03LogY ^ 2) * q11EdgeS001G029082F03LogH2)) = N3.frac (3484825528194630343915986502282164800186930372603905967910151485584118226499236538558768024250700003) (10443342126917713801546518745612761594607098835146410491256353982932846057451464615075290461972528265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10443342126917713801546518745612761594607098835146410491256353982932846057451464615075290461972528265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10443342126917713801546518745612761594607098835146410491256353982932846057451464615075290461972528265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3484825528194630343915986502282164800186930372603905967910151485584118226499236538558768024250700003 : Int) * 10443342126917713801546518745612761594607098835146410491256353982932846057451464615075290461972528265 = (3484825528194630343915986502282164800186930372603905967910151485584118226499236538558768024250700003 : Int) * 10443342126917713801546518745612761594607098835146410491256353982932846057451464615075290461972528265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082F03LogY ^ 2) * q11EdgeS001G029082F03LogH2)) = q11EdgeS001G029082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F03LogY ^ 2) 1 4 q11EdgeS001G029082F03LogH2 q11EdgeS001G029082F03LogH1 q11EdgeS001G029082F03LogH2_exact hBridge32
theorem q11EdgeS001G029082F03LogH0_exact : hsum (q11EdgeS001G029082F03LogY ^ 2) 0 6 = q11EdgeS001G029082F03LogH0 := by
  have hBridge1 : q11EdgeS001G029082F03LogY = N3.frac (48356595487) (1147868223263) := rfl
  have hInt2 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48356595487 : Int) * (48356595487 : Int) * (1317601457976956414367169 : Int) = (2338360327093348767169 : Int) * 1147868223263 * 1147868223263 := rfl
  have hBridge6 : (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) = N3.frac (2338360327093348767169) (1317601457976956414367169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F03LogY ^ 2) = (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) := pow_two q11EdgeS001G029082F03LogY
  have hBridge8 : (q11EdgeS001G029082F03LogY ^ 2) = N3.frac (2338360327093348767169) (1317601457976956414367169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F03LogH0 = N3.frac (13768311590340921150047335523183526046493743793800360589029594648900637862798212932398282156196947447643459250641298255133292) (13760162812578948702349835986532631701545612309144078350457965999131729433999550206268437880853449256927346008920032940531785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F03LogH1 = N3.frac (3484825528194630343915986502282164800186930372603905967910151485584118226499236538558768024250700003) (10443342126917713801546518745612761594607098835146410491256353982932846057451464615075290461972528265) := rfl
  have hInt19 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10443342126917713801546518745612761594607098835146410491256353982932846057451464615075290461972528265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13760162812578948702349835986532631701545612309144078350457965999131729433999550206268437880853449256927346008920032940531785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2338360327093348767169 : Int) * (3484825528194630343915986502282164800186930372603905967910151485584118226499236538558768024250700003 : Int) * (13760162812578948702349835986532631701545612309144078350457965999131729433999550206268437880853449256927346008920032940531785 : Int) = (8148777761972447697499536650894344948131484656282238571628649768908428798662726129844275343498190716113241721265314601507 : Int) * 1317601457976956414367169 * 10443342126917713801546518745612761594607098835146410491256353982932846057451464615075290461972528265 := rfl
  have hBridge23 : ((q11EdgeS001G029082F03LogY ^ 2) * q11EdgeS001G029082F03LogH1) = N3.frac (8148777761972447697499536650894344948131484656282238571628649768908428798662726129844275343498190716113241721265314601507) (13760162812578948702349835986532631701545612309144078350457965999131729433999550206268437880853449256927346008920032940531785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13760162812578948702349835986532631701545612309144078350457965999131729433999550206268437880853449256927346008920032940531785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13760162812578948702349835986532631701545612309144078350457965999131729433999550206268437880853449256927346008920032940531785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13760162812578948702349835986532631701545612309144078350457965999131729433999550206268437880853449256927346008920032940531785 + (8148777761972447697499536650894344948131484656282238571628649768908428798662726129844275343498190716113241721265314601507 : Int) * 1) * (13760162812578948702349835986532631701545612309144078350457965999131729433999550206268437880853449256927346008920032940531785 : Int) = (13768311590340921150047335523183526046493743793800360589029594648900637862798212932398282156196947447643459250641298255133292 : Int) * 1 * 13760162812578948702349835986532631701545612309144078350457965999131729433999550206268437880853449256927346008920032940531785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082F03LogY ^ 2) * q11EdgeS001G029082F03LogH1)) = N3.frac (13768311590340921150047335523183526046493743793800360589029594648900637862798212932398282156196947447643459250641298255133292) (13760162812578948702349835986532631701545612309144078350457965999131729433999550206268437880853449256927346008920032940531785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13760162812578948702349835986532631701545612309144078350457965999131729433999550206268437880853449256927346008920032940531785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13760162812578948702349835986532631701545612309144078350457965999131729433999550206268437880853449256927346008920032940531785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13768311590340921150047335523183526046493743793800360589029594648900637862798212932398282156196947447643459250641298255133292 : Int) * 13760162812578948702349835986532631701545612309144078350457965999131729433999550206268437880853449256927346008920032940531785 = (13768311590340921150047335523183526046493743793800360589029594648900637862798212932398282156196947447643459250641298255133292 : Int) * 13760162812578948702349835986532631701545612309144078350457965999131729433999550206268437880853449256927346008920032940531785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082F03LogY ^ 2) * q11EdgeS001G029082F03LogH1)) = q11EdgeS001G029082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F03LogY ^ 2) 0 5 q11EdgeS001G029082F03LogH1 q11EdgeS001G029082F03LogH0 q11EdgeS001G029082F03LogH1_exact hBridge32
theorem q11EdgeS001G029082F03LogP0_exact : (q11EdgeS001G029082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G029082F03LogP0 := by
  have hBridge1 : q11EdgeS001G029082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G029082F03LogP1_exact : (q11EdgeS001G029082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G029082F03LogP1 := by
  have hBridge1 : q11EdgeS001G029082F03LogP1 = N3.frac (2338360327093348767169) (1317601457976956414367169) := rfl
  have hBridge2 : q11EdgeS001G029082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082F03LogY = N3.frac (48356595487) (1147868223263) := rfl
  have hInt4 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48356595487 : Int) * (48356595487 : Int) * (1317601457976956414367169 : Int) = (2338360327093348767169 : Int) * 1147868223263 * 1147868223263 := rfl
  have hBridge8 : (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) = N3.frac (2338360327093348767169) (1317601457976956414367169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F03LogY ^ 2) = (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) := pow_two q11EdgeS001G029082F03LogY
  have hBridge10 : (q11EdgeS001G029082F03LogY ^ 2) = N3.frac (2338360327093348767169) (1317601457976956414367169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2338360327093348767169 : Int) * (1317601457976956414367169 : Int) = (2338360327093348767169 : Int) * 1 * 1317601457976956414367169 := rfl
  have hBridge15 : (q11EdgeS001G029082F03LogP0 * (q11EdgeS001G029082F03LogY ^ 2)) = N3.frac (2338360327093348767169) (1317601457976956414367169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2338360327093348767169 : Int) * 1317601457976956414367169 = (2338360327093348767169 : Int) * 1317601457976956414367169 := rfl
  have hBridge19 : (q11EdgeS001G029082F03LogP0 * (q11EdgeS001G029082F03LogY ^ 2)) = q11EdgeS001G029082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F03LogY ^ 2) 0 q11EdgeS001G029082F03LogP0 q11EdgeS001G029082F03LogP1 q11EdgeS001G029082F03LogP0_exact hBridge19
theorem q11EdgeS001G029082F03LogP2_exact : (q11EdgeS001G029082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G029082F03LogP2 := by
  have hBridge1 : q11EdgeS001G029082F03LogP2 = N3.frac (5467929019324113036453413400857972172274561) (1736073602063001239945799050303621615278745074561) := rfl
  have hBridge2 : q11EdgeS001G029082F03LogP1 = N3.frac (2338360327093348767169) (1317601457976956414367169) := rfl
  have hBridge3 : q11EdgeS001G029082F03LogY = N3.frac (48356595487) (1147868223263) := rfl
  have hInt4 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48356595487 : Int) * (48356595487 : Int) * (1317601457976956414367169 : Int) = (2338360327093348767169 : Int) * 1147868223263 * 1147868223263 := rfl
  have hBridge8 : (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) = N3.frac (2338360327093348767169) (1317601457976956414367169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F03LogY ^ 2) = (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) := pow_two q11EdgeS001G029082F03LogY
  have hBridge10 : (q11EdgeS001G029082F03LogY ^ 2) = N3.frac (2338360327093348767169) (1317601457976956414367169) := hBridge9.trans hBridge8
  have hInt11 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1736073602063001239945799050303621615278745074561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2338360327093348767169 : Int) * (2338360327093348767169 : Int) * (1736073602063001239945799050303621615278745074561 : Int) = (5467929019324113036453413400857972172274561 : Int) * 1317601457976956414367169 * 1317601457976956414367169 := rfl
  have hBridge15 : (q11EdgeS001G029082F03LogP1 * (q11EdgeS001G029082F03LogY ^ 2)) = N3.frac (5467929019324113036453413400857972172274561) (1736073602063001239945799050303621615278745074561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1736073602063001239945799050303621615278745074561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1736073602063001239945799050303621615278745074561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5467929019324113036453413400857972172274561 : Int) * 1736073602063001239945799050303621615278745074561 = (5467929019324113036453413400857972172274561 : Int) * 1736073602063001239945799050303621615278745074561 := rfl
  have hBridge19 : (q11EdgeS001G029082F03LogP1 * (q11EdgeS001G029082F03LogY ^ 2)) = q11EdgeS001G029082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F03LogY ^ 2) 1 q11EdgeS001G029082F03LogP1 q11EdgeS001G029082F03LogP2 q11EdgeS001G029082F03LogP1_exact hBridge19
theorem q11EdgeS001G029082F03LogP3_exact : (q11EdgeS001G029082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G029082F03LogP3 := by
  have hBridge1 : q11EdgeS001G029082F03LogP3 = N3.frac (12785988290149946711827671809883757186388838102888586151930687809) (2287453109233516880894356531560139629486858847349688078700558734535487809) := rfl
  have hBridge2 : q11EdgeS001G029082F03LogP2 = N3.frac (5467929019324113036453413400857972172274561) (1736073602063001239945799050303621615278745074561) := rfl
  have hBridge3 : q11EdgeS001G029082F03LogY = N3.frac (48356595487) (1147868223263) := rfl
  have hInt4 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48356595487 : Int) * (48356595487 : Int) * (1317601457976956414367169 : Int) = (2338360327093348767169 : Int) * 1147868223263 * 1147868223263 := rfl
  have hBridge8 : (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) = N3.frac (2338360327093348767169) (1317601457976956414367169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F03LogY ^ 2) = (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) := pow_two q11EdgeS001G029082F03LogY
  have hBridge10 : (q11EdgeS001G029082F03LogY ^ 2) = N3.frac (2338360327093348767169) (1317601457976956414367169) := hBridge9.trans hBridge8
  have hInt11 : (1736073602063001239945799050303621615278745074561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2287453109233516880894356531560139629486858847349688078700558734535487809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5467929019324113036453413400857972172274561 : Int) * (2338360327093348767169 : Int) * (2287453109233516880894356531560139629486858847349688078700558734535487809 : Int) = (12785988290149946711827671809883757186388838102888586151930687809 : Int) * 1736073602063001239945799050303621615278745074561 * 1317601457976956414367169 := rfl
  have hBridge15 : (q11EdgeS001G029082F03LogP2 * (q11EdgeS001G029082F03LogY ^ 2)) = N3.frac (12785988290149946711827671809883757186388838102888586151930687809) (2287453109233516880894356531560139629486858847349688078700558734535487809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2287453109233516880894356531560139629486858847349688078700558734535487809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2287453109233516880894356531560139629486858847349688078700558734535487809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12785988290149946711827671809883757186388838102888586151930687809 : Int) * 2287453109233516880894356531560139629486858847349688078700558734535487809 = (12785988290149946711827671809883757186388838102888586151930687809 : Int) * 2287453109233516880894356531560139629486858847349688078700558734535487809 := rfl
  have hBridge19 : (q11EdgeS001G029082F03LogP2 * (q11EdgeS001G029082F03LogY ^ 2)) = q11EdgeS001G029082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F03LogY ^ 2) 2 q11EdgeS001G029082F03LogP2 q11EdgeS001G029082F03LogP3 q11EdgeS001G029082F03LogP2_exact hBridge19
theorem q11EdgeS001G029082F03LogP4_exact : (q11EdgeS001G029082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G029082F03LogP4 := by
  have hBridge1 : q11EdgeS001G029082F03LogP4 = N3.frac (29898247760366756516024697212708622760584987097967756142763297121432328979108367742721) (3013951551780003983130308440292283288486897210720464788241372000846420218600711288622017449342721) := rfl
  have hBridge2 : q11EdgeS001G029082F03LogP3 = N3.frac (12785988290149946711827671809883757186388838102888586151930687809) (2287453109233516880894356531560139629486858847349688078700558734535487809) := rfl
  have hBridge3 : q11EdgeS001G029082F03LogY = N3.frac (48356595487) (1147868223263) := rfl
  have hInt4 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48356595487 : Int) * (48356595487 : Int) * (1317601457976956414367169 : Int) = (2338360327093348767169 : Int) * 1147868223263 * 1147868223263 := rfl
  have hBridge8 : (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) = N3.frac (2338360327093348767169) (1317601457976956414367169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F03LogY ^ 2) = (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) := pow_two q11EdgeS001G029082F03LogY
  have hBridge10 : (q11EdgeS001G029082F03LogY ^ 2) = N3.frac (2338360327093348767169) (1317601457976956414367169) := hBridge9.trans hBridge8
  have hInt11 : (2287453109233516880894356531560139629486858847349688078700558734535487809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3013951551780003983130308440292283288486897210720464788241372000846420218600711288622017449342721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12785988290149946711827671809883757186388838102888586151930687809 : Int) * (2338360327093348767169 : Int) * (3013951551780003983130308440292283288486897210720464788241372000846420218600711288622017449342721 : Int) = (29898247760366756516024697212708622760584987097967756142763297121432328979108367742721 : Int) * 2287453109233516880894356531560139629486858847349688078700558734535487809 * 1317601457976956414367169 := rfl
  have hBridge15 : (q11EdgeS001G029082F03LogP3 * (q11EdgeS001G029082F03LogY ^ 2)) = N3.frac (29898247760366756516024697212708622760584987097967756142763297121432328979108367742721) (3013951551780003983130308440292283288486897210720464788241372000846420218600711288622017449342721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3013951551780003983130308440292283288486897210720464788241372000846420218600711288622017449342721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3013951551780003983130308440292283288486897210720464788241372000846420218600711288622017449342721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29898247760366756516024697212708622760584987097967756142763297121432328979108367742721 : Int) * 3013951551780003983130308440292283288486897210720464788241372000846420218600711288622017449342721 = (29898247760366756516024697212708622760584987097967756142763297121432328979108367742721 : Int) * 3013951551780003983130308440292283288486897210720464788241372000846420218600711288622017449342721 := rfl
  have hBridge19 : (q11EdgeS001G029082F03LogP3 * (q11EdgeS001G029082F03LogY ^ 2)) = q11EdgeS001G029082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F03LogY ^ 2) 3 q11EdgeS001G029082F03LogP3 q11EdgeS001G029082F03LogP4 q11EdgeS001G029082F03LogP3_exact hBridge19
theorem q11EdgeS001G029082F03LogP5_exact : (q11EdgeS001G029082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G029082F03LogP5 := by
  have hBridge1 : q11EdgeS001G029082F03LogP5 = N3.frac (69912876412449190975684443774447426751724013635611165280293303201710840047226773360965527915401892723526849) (3971186958897243492741655407368724877790941503360484372426541413890831005483275672804743977158282613831845890020211526849) := rfl
  have hBridge2 : q11EdgeS001G029082F03LogP4 = N3.frac (29898247760366756516024697212708622760584987097967756142763297121432328979108367742721) (3013951551780003983130308440292283288486897210720464788241372000846420218600711288622017449342721) := rfl
  have hBridge3 : q11EdgeS001G029082F03LogY = N3.frac (48356595487) (1147868223263) := rfl
  have hInt4 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48356595487 : Int) * (48356595487 : Int) * (1317601457976956414367169 : Int) = (2338360327093348767169 : Int) * 1147868223263 * 1147868223263 := rfl
  have hBridge8 : (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) = N3.frac (2338360327093348767169) (1317601457976956414367169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F03LogY ^ 2) = (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) := pow_two q11EdgeS001G029082F03LogY
  have hBridge10 : (q11EdgeS001G029082F03LogY ^ 2) = N3.frac (2338360327093348767169) (1317601457976956414367169) := hBridge9.trans hBridge8
  have hInt11 : (3013951551780003983130308440292283288486897210720464788241372000846420218600711288622017449342721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3971186958897243492741655407368724877790941503360484372426541413890831005483275672804743977158282613831845890020211526849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29898247760366756516024697212708622760584987097967756142763297121432328979108367742721 : Int) * (2338360327093348767169 : Int) * (3971186958897243492741655407368724877790941503360484372426541413890831005483275672804743977158282613831845890020211526849 : Int) = (69912876412449190975684443774447426751724013635611165280293303201710840047226773360965527915401892723526849 : Int) * 3013951551780003983130308440292283288486897210720464788241372000846420218600711288622017449342721 * 1317601457976956414367169 := rfl
  have hBridge15 : (q11EdgeS001G029082F03LogP4 * (q11EdgeS001G029082F03LogY ^ 2)) = N3.frac (69912876412449190975684443774447426751724013635611165280293303201710840047226773360965527915401892723526849) (3971186958897243492741655407368724877790941503360484372426541413890831005483275672804743977158282613831845890020211526849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3971186958897243492741655407368724877790941503360484372426541413890831005483275672804743977158282613831845890020211526849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3971186958897243492741655407368724877790941503360484372426541413890831005483275672804743977158282613831845890020211526849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69912876412449190975684443774447426751724013635611165280293303201710840047226773360965527915401892723526849 : Int) * 3971186958897243492741655407368724877790941503360484372426541413890831005483275672804743977158282613831845890020211526849 = (69912876412449190975684443774447426751724013635611165280293303201710840047226773360965527915401892723526849 : Int) * 3971186958897243492741655407368724877790941503360484372426541413890831005483275672804743977158282613831845890020211526849 := rfl
  have hBridge19 : (q11EdgeS001G029082F03LogP4 * (q11EdgeS001G029082F03LogY ^ 2)) = q11EdgeS001G029082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F03LogY ^ 2) 4 q11EdgeS001G029082F03LogP4 q11EdgeS001G029082F03LogP5 q11EdgeS001G029082F03LogP4_exact hBridge19
theorem q11EdgeS001G029082F03LogP6_exact : (q11EdgeS001G029082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G029082F03LogP6 := by
  have hBridge1 : q11EdgeS001G029082F03LogP6 = N3.frac (163481496555851557903127716534661582145786076730198050207894543005429583076884320649534213922602700863815184433830046115821220481) (5232441726942083711466087231006025126402610972856938402795391555049639036442295846614023808544776735223307231847028895977246283377694805587620481) := rfl
  have hBridge2 : q11EdgeS001G029082F03LogP5 = N3.frac (69912876412449190975684443774447426751724013635611165280293303201710840047226773360965527915401892723526849) (3971186958897243492741655407368724877790941503360484372426541413890831005483275672804743977158282613831845890020211526849) := rfl
  have hBridge3 : q11EdgeS001G029082F03LogY = N3.frac (48356595487) (1147868223263) := rfl
  have hInt4 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48356595487 : Int) * (48356595487 : Int) * (1317601457976956414367169 : Int) = (2338360327093348767169 : Int) * 1147868223263 * 1147868223263 := rfl
  have hBridge8 : (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) = N3.frac (2338360327093348767169) (1317601457976956414367169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F03LogY ^ 2) = (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) := pow_two q11EdgeS001G029082F03LogY
  have hBridge10 : (q11EdgeS001G029082F03LogY ^ 2) = N3.frac (2338360327093348767169) (1317601457976956414367169) := hBridge9.trans hBridge8
  have hInt11 : (3971186958897243492741655407368724877790941503360484372426541413890831005483275672804743977158282613831845890020211526849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5232441726942083711466087231006025126402610972856938402795391555049639036442295846614023808544776735223307231847028895977246283377694805587620481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69912876412449190975684443774447426751724013635611165280293303201710840047226773360965527915401892723526849 : Int) * (2338360327093348767169 : Int) * (5232441726942083711466087231006025126402610972856938402795391555049639036442295846614023808544776735223307231847028895977246283377694805587620481 : Int) = (163481496555851557903127716534661582145786076730198050207894543005429583076884320649534213922602700863815184433830046115821220481 : Int) * 3971186958897243492741655407368724877790941503360484372426541413890831005483275672804743977158282613831845890020211526849 * 1317601457976956414367169 := rfl
  have hBridge15 : (q11EdgeS001G029082F03LogP5 * (q11EdgeS001G029082F03LogY ^ 2)) = N3.frac (163481496555851557903127716534661582145786076730198050207894543005429583076884320649534213922602700863815184433830046115821220481) (5232441726942083711466087231006025126402610972856938402795391555049639036442295846614023808544776735223307231847028895977246283377694805587620481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5232441726942083711466087231006025126402610972856938402795391555049639036442295846614023808544776735223307231847028895977246283377694805587620481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5232441726942083711466087231006025126402610972856938402795391555049639036442295846614023808544776735223307231847028895977246283377694805587620481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (163481496555851557903127716534661582145786076730198050207894543005429583076884320649534213922602700863815184433830046115821220481 : Int) * 5232441726942083711466087231006025126402610972856938402795391555049639036442295846614023808544776735223307231847028895977246283377694805587620481 = (163481496555851557903127716534661582145786076730198050207894543005429583076884320649534213922602700863815184433830046115821220481 : Int) * 5232441726942083711466087231006025126402610972856938402795391555049639036442295846614023808544776735223307231847028895977246283377694805587620481 := rfl
  have hBridge19 : (q11EdgeS001G029082F03LogP5 * (q11EdgeS001G029082F03LogY ^ 2)) = q11EdgeS001G029082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F03LogY ^ 2) 5 q11EdgeS001G029082F03LogP5 q11EdgeS001G029082F03LogP6 q11EdgeS001G029082F03LogP5_exact hBridge19
def q11EdgeS001G029082F03LogPositive : QI := ⟨((975827677395 : Rat) / 274877906944), ((1951655354791 : Rat) / 549755813888)⟩
theorem q11EdgeS001G029082F03LogPositive_exact : logPos q11EdgeS001G029082F03LogArgument q11EdgeS001G029082F03LogK = q11EdgeS001G029082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G029082F03LogArgument q11EdgeS001G029082F03LogK q11EdgeS001G029082F03LogDown q11EdgeS001G029082F03LogUp q11EdgeS001G029082F03LogY q11EdgeS001G029082F03LogH0 q11EdgeS001G029082F03LogP6 q11EdgeS001G029082F03LogPositive
    q11EdgeS001G029082F03LogDown_exact q11EdgeS001G029082F03LogUp_exact q11EdgeS001G029082F03LogY_exact q11EdgeS001G029082F03LogH0_exact q11EdgeS001G029082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F03LogDown = N3.frac (598112409375) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G029082F03LogUp = N3.frac (1196224818751) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G029082F03LogY = N3.frac (48356595487) (1147868223263) := rfl
  have hBridge7 : q11EdgeS001G029082F03LogH0 = N3.frac (13768311590340921150047335523183526046493743793800360589029594648900637862798212932398282156196947447643459250641298255133292) (13760162812578948702349835986532631701545612309144078350457965999131729433999550206268437880853449256927346008920032940531785) := rfl
  have hBridge8 : q11EdgeS001G029082F03LogP6 = N3.frac (163481496555851557903127716534661582145786076730198050207894543005429583076884320649534213922602700863815184433830046115821220481) (5232441726942083711466087231006025126402610972856938402795391555049639036442295846614023808544776735223307231847028895977246283377694805587620481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (598112409375 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598112409374 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G029082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1147868223263 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1147868223262 rfl
  have hInt15 : (0 : Int) * 1147868223263 ≤ (48356595487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48356595487 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G029082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13760162812578948702349835986532631701545612309144078350457965999131729433999550206268437880853449256927346008920032940531785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15794853639484602713882725666920670747224710492250635904417849273788202866093504319210516955529733684634320257937072360895653386327914455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48356595487 : Int) * (13768311590340921150047335523183526046493743793800360589029594648900637862798212932398282156196947447643459250641298255133292 : Int) * (15794853639484602713882725666920670747224710492250635904417849273788202866093504319210516955529733684634320257937072360895653386327914455 : Int) = (665788674113089580475801834796751279492626323313020775438441158308467934387609388678475807000905938029891870384629405059999522510653204 : Int) * 1147868223263 * 13760162812578948702349835986532631701545612309144078350457965999131729433999550206268437880853449256927346008920032940531785 := rfl
  have hBridge21 : (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogH0) = N3.frac (665788674113089580475801834796751279492626323313020775438441158308467934387609388678475807000905938029891870384629405059999522510653204) (15794853639484602713882725666920670747224710492250635904417849273788202866093504319210516955529733684634320257937072360895653386327914455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (15794853639484602713882725666920670747224710492250635904417849273788202866093504319210516955529733684634320257937072360895653386327914455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15794853639484602713882725666920670747224710492250635904417849273788202866093504319210516955529733684634320257937072360895653386327914455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (665788674113089580475801834796751279492626323313020775438441158308467934387609388678475807000905938029891870384629405059999522510653204 : Int) * (15794853639484602713882725666920670747224710492250635904417849273788202866093504319210516955529733684634320257937072360895653386327914455 : Int) = (1331577348226179160951603669593502558985252646626041550876882316616935868775218777356951614001811876059783740769258810119999045021306408 : Int) * 1 * 15794853639484602713882725666920670747224710492250635904417849273788202866093504319210516955529733684634320257937072360895653386327914455 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogH0)) = N3.frac (1331577348226179160951603669593502558985252646626041550876882316616935868775218777356951614001811876059783740769258810119999045021306408) (15794853639484602713882725666920670747224710492250635904417849273788202866093504319210516955529733684634320257937072360895653386327914455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5232441726942083711466087231006025126402610972856938402795391555049639036442295846614023808544776735223307231847028895977246283377694805587620481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6006153588432193027983590290733457505891700048217481803498579136819223816530505442077443883653473348639795461767027868630822139376124746854526126193419449503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48356595487 : Int) * (163481496555851557903127716534661582145786076730198050207894543005429583076884320649534213922602700863815184433830046115821220481 : Int) * (6006153588432193027983590290733457505891700048217481803498579136819223816530505442077443883653473348639795461767027868630822139376124746854526126193419449503 : Int) = (7905408598560697488340304920564631542263198774078930751299272670068283593511955913942327077621822331885176349195018658129322309610356569247 : Int) * 1147868223263 * 5232441726942083711466087231006025126402610972856938402795391555049639036442295846614023808544776735223307231847028895977246283377694805587620481 := rfl
  have hBridge31 : (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogP6) = N3.frac (7905408598560697488340304920564631542263198774078930751299272670068283593511955913942327077621822331885176349195018658129322309610356569247) (6006153588432193027983590290733457505891700048217481803498579136819223816530505442077443883653473348639795461767027868630822139376124746854526126193419449503) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1147868223263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (48356595487 : Int) * (48356595487 : Int) * (1317601457976956414367169 : Int) = (2338360327093348767169 : Int) * 1147868223263 * 1147868223263 := rfl
  have hBridge36 : (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) = N3.frac (2338360327093348767169) (1317601457976956414367169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G029082F03LogY ^ 2) = (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogY) := pow_two q11EdgeS001G029082F03LogY
  have hBridge38 : (q11EdgeS001G029082F03LogY ^ 2) = N3.frac (2338360327093348767169) (1317601457976956414367169) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1317601457976956414367169 - (2338360327093348767169 : Int) * 1) * (1317601457976956414367169 : Int) = (1315263097649863065600000 : Int) * 1 * 1317601457976956414367169 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G029082F03LogY ^ 2)) = N3.frac (1315263097649863065600000) (1317601457976956414367169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6006153588432193027983590290733457505891700048217481803498579136819223816530505442077443883653473348639795461767027868630822139376124746854526126193419449503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1317601457976956414367169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5995494408310167981568479012732288496710230441779410947310389526786806561658053108843270458594527077090530729925597576421323908537047357861023592952627200000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1315263097649863065600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (7905408598560697488340304920564631542263198774078930751299272670068283593511955913942327077621822331885176349195018658129322309610356569247 : Int) * 1317601457976956414367169 * (5995494408310167981568479012732288496710230441779410947310389526786806561658053108843270458594527077090530729925597576421323908537047357861023592952627200000 : Int) = (7905408598560697488340304920564631542263198774078930751299272670068283593511955913942327077621822331885176349195018658129322309610356569247 : Int) * 6006153588432193027983590290733457505891700048217481803498579136819223816530505442077443883653473348639795461767027868630822139376124746854526126193419449503 * (1315263097649863065600000 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogP6) / ((1 : Rat) - (q11EdgeS001G029082F03LogY ^ 2))) = N3.frac (7905408598560697488340304920564631542263198774078930751299272670068283593511955913942327077621822331885176349195018658129322309610356569247) (5995494408310167981568479012732288496710230441779410947310389526786806561658053108843270458594527077090530729925597576421323908537047357861023592952627200000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5995494408310167981568479012732288496710230441779410947310389526786806561658053108843270458594527077090530729925597576421323908537047357861023592952627200000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2997747204155083990784239506366144248355115220889705473655194763393403280829026554421635229297263538545265364962798788210661954268523678930511796476313600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (7905408598560697488340304920564631542263198774078930751299272670068283593511955913942327077621822331885176349195018658129322309610356569247 : Int) * (2997747204155083990784239506366144248355115220889705473655194763393403280829026554421635229297263538545265364962798788210661954268523678930511796476313600000 : Int) = (7905408598560697488340304920564631542263198774078930751299272670068283593511955913942327077621822331885176349195018658129322309610356569247 : Int) * 1 * 5995494408310167981568479012732288496710230441779410947310389526786806561658053108843270458594527077090530729925597576421323908537047357861023592952627200000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogP6) / ((1 : Rat) - (q11EdgeS001G029082F03LogY ^ 2)))) = N3.frac (7905408598560697488340304920564631542263198774078930751299272670068283593511955913942327077621822331885176349195018658129322309610356569247) (2997747204155083990784239506366144248355115220889705473655194763393403280829026554421635229297263538545265364962798788210661954268523678930511796476313600000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G029082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G029082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G029082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G029082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1196224818751 : Int) * 549755813888 - (598112409375 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G029082F03LogUp - q11EdgeS001G029082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1196224818750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (598112409375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1196224818750 : Int) = (1 : Int) * 1099511627776 * (598112409375 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G029082F03LogUp - q11EdgeS001G029082F03LogDown) / q11EdgeS001G029082F03LogDown) = N3.frac (1) (1196224818750) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (15794853639484602713882725666920670747224710492250635904417849273788202866093504319210516955529733684634320257937072360895653386327914455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2997747204155083990784239506366144248355115220889705473655194763393403280829026554421635229297263538545265364962798788210661954268523678930511796476313600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (230826534719941467290386441990193107123343872008507321471449996781292052623835044690465912655889292467985433102135506692220970478676323277649408328676147200000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1331577348226179160951603669593502558985252646626041550876882316616935868775218777356951614001811876059783740769258810119999045021306408 : Int) * 2997747204155083990784239506366144248355115220889705473655194763393403280829026554421635229297263538545265364962798788210661954268523678930511796476313600000 - (7905408598560697488340304920564631542263198774078930751299272670068283593511955913942327077621822331885176349195018658129322309610356569247 : Int) * 15794853639484602713882725666920670747224710492250635904417849273788202866093504319210516955529733684634320257937072360895653386327914455) * (230826534719941467290386441990193107123343872008507321471449996781292052623835044690465912655889292467985433102135506692220970478676323277649408328676147200000 : Int) = (19459717197648386028081884814125847628536650584883539258888407290410718192875911188296837147079884549372555798287667285311544647274194217804895222444814887981 : Int) * 15794853639484602713882725666920670747224710492250635904417849273788202866093504319210516955529733684634320257937072360895653386327914455 * 2997747204155083990784239506366144248355115220889705473655194763393403280829026554421635229297263538545265364962798788210661954268523678930511796476313600000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogP6) / ((1 : Rat) - (q11EdgeS001G029082F03LogY ^ 2))))) = N3.frac (19459717197648386028081884814125847628536650584883539258888407290410718192875911188296837147079884549372555798287667285311544647274194217804895222444814887981) (230826534719941467290386441990193107123343872008507321471449996781292052623835044690465912655889292467985433102135506692220970478676323277649408328676147200000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G029082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (230826534719941467290386441990193107123343872008507321471449996781292052623835044690465912655889292467985433102135506692220970478676323277649408328676147200000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7044266806638838723461500304876498630473140625259622847639465233804078754389497213454159932125527724242719516056381429816313796346323342213421885030400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((19459717197648386028081884814125847628536650584883539258888407290410718192875911188296837147079884549372555798287667285311544647274194217804895222444814887981 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 230826534719941467290386441990193107123343872008507321471449996781292052623835044690465912655889292467985433102135506692220970478676323277649408328676147200000) * (7044266806638838723461500304876498630473140625259622847639465233804078754389497213454159932125527724242719516056381429816313796346323342213421885030400000000000000000000 : Int) = (25007431820538243168399276532074818456022864962420029439477718294629633003317608144153770215048661625403912431909900330149905855079700921302865584484049238523656933272009 : Int) * 230826534719941467290386441990193107123343872008507321471449996781292052623835044690465912655889292467985433102135506692220970478676323277649408328676147200000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogP6) / ((1 : Rat) - (q11EdgeS001G029082F03LogY ^ 2))))) + ((q11EdgeS001G029082F03LogK : Rat) * L2.lo)) = N3.frac (25007431820538243168399276532074818456022864962420029439477718294629633003317608144153770215048661625403912431909900330149905855079700921302865584484049238523656933272009) (7044266806638838723461500304876498630473140625259622847639465233804078754389497213454159932125527724242719516056381429816313796346323342213421885030400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (15794853639484602713882725666920670747224710492250635904417849273788202866093504319210516955529733684634320257937072360895653386327914455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2997747204155083990784239506366144248355115220889705473655194763393403280829026554421635229297263538545265364962798788210661954268523678930511796476313600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (25647392746660163032265160221132567458149319112056369052383332975699116958203893854496212517321032496442825900237278521357885608741813697516600925408460800000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1331577348226179160951603669593502558985252646626041550876882316616935868775218777356951614001811876059783740769258810119999045021306408 : Int) * 2997747204155083990784239506366144248355115220889705473655194763393403280829026554421635229297263538545265364962798788210661954268523678930511796476313600000 + (7905408598560697488340304920564631542263198774078930751299272670068283593511955913942327077621822331885176349195018658129322309610356569247 : Int) * 15794853639484602713882725666920670747224710492250635904417849273788202866093504319210516955529733684634320257937072360895653386327914455) * (25647392746660163032265160221132567458149319112056369052383332975699116958203893854496212517321032496442825900237278521357885608741813697516600925408460800000 : Int) = (2162190799738709693946089888052584536993734261315199640824557610951783765884878042090278949769010588498991750227589599514300269256340841080058989159969616891 : Int) * 15794853639484602713882725666920670747224710492250635904417849273788202866093504319210516955529733684634320257937072360895653386327914455 * 2997747204155083990784239506366144248355115220889705473655194763393403280829026554421635229297263538545265364962798788210661954268523678930511796476313600000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogP6) / ((1 : Rat) - (q11EdgeS001G029082F03LogY ^ 2))))) = N3.frac (2162190799738709693946089888052584536993734261315199640824557610951783765884878042090278949769010588498991750227589599514300269256340841080058989159969616891) (25647392746660163032265160221132567458149319112056369052383332975699116958203893854496212517321032496442825900237278521357885608741813697516600925408460800000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (25647392746660163032265160221132567458149319112056369052383332975699116958203893854496212517321032496442825900237278521357885608741813697516600925408460800000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1196224818750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (230826534719941467290386441990193107123343872008507321471449996781292052623835044690465912655889292467985433102135506692220970478676323277649408328676147200000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2162190799738709693946089888052584536993734261315199640824557610951783765884878042090278949769010588498991750227589599514300269256340841080058989159969616891 : Int) * 1196224818750 + (1 : Int) * 25647392746660163032265160221132567458149319112056369052383332975699116958203893854496212517321032496442825900237278521357885608741813697516600925408460800000) * (230826534719941467290386441990193107123343872008507321471449996781292052623835044690465912655889292467985433102135506692220970478676323277649408328676147200000 : Int) = (19459717197841349748132957807980259309512537261733938852618627864310915886349367783514334742279264654324180699692307059030032230143781782877025255836663550931 : Int) * 25647392746660163032265160221132567458149319112056369052383332975699116958203893854496212517321032496442825900237278521357885608741813697516600925408460800000 * 1196224818750 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogP6) / ((1 : Rat) - (q11EdgeS001G029082F03LogY ^ 2))))) + ((q11EdgeS001G029082F03LogUp - q11EdgeS001G029082F03LogDown) / q11EdgeS001G029082F03LogDown)) = N3.frac (19459717197841349748132957807980259309512537261733938852618627864310915886349367783514334742279264654324180699692307059030032230143781782877025255836663550931) (230826534719941467290386441990193107123343872008507321471449996781292052623835044690465912655889292467985433102135506692220970478676323277649408328676147200000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G029082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (230826534719941467290386441990193107123343872008507321471449996781292052623835044690465912655889292467985433102135506692220970478676323277649408328676147200000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7044266806638838723461500304876498630473140625259622847639465233804078754389497213454159932125527724242719516056381429816313796346323342213421885030400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((19459717197841349748132957807980259309512537261733938852618627864310915886349367783514334742279264654324180699692307059030032230143781782877025255836663550931 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 230826534719941467290386441990193107123343872008507321471449996781292052623835044690465912655889292467985433102135506692220970478676323277649408328676147200000) * (7044266806638838723461500304876498630473140625259622847639465233804078754389497213454159932125527724242719516056381429816313796346323342213421885030400000000000000000000 : Int) = (25007431820544131953836447115188042302990266661846340631169214264293412736619326484581137093049105818775615143844839485303055719227047878655564403019975455544477460665911 : Int) * 230826534719941467290386441990193107123343872008507321471449996781292052623835044690465912655889292467985433102135506692220970478676323277649408328676147200000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogP6) / ((1 : Rat) - (q11EdgeS001G029082F03LogY ^ 2))))) + ((q11EdgeS001G029082F03LogUp - q11EdgeS001G029082F03LogDown) / q11EdgeS001G029082F03LogDown)) + ((q11EdgeS001G029082F03LogK : Rat) * L2.hi)) = N3.frac (25007431820544131953836447115188042302990266661846340631169214264293412736619326484581137093049105818775615143844839485303055719227047878655564403019975455544477460665911) (7044266806638838723461500304876498630473140625259622847639465233804078754389497213454159932125527724242719516056381429816313796346323342213421885030400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7044266806638838723461500304876498630473140625259622847639465233804078754389497213454159932125527724242719516056381429816313796346323342213421885030400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3903310709580 : Int) * 7044266806638838723461500304876498630473140625259622847639465233804078754389497213454159932125527724242719516056381429816313796346323342213421885030400000000000000000000 ≤ (25007431820538243168399276532074818456022864962420029439477718294629633003317608144153770215048661625403912431909900330149905855079700921302865584484049238523656933272009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5056622084310075243467711623374580792220308083205647639063297028964030954236619727921255852269629121268874469592023335324141877771667631474823485647321786094829367721984 rfl
  have hInt114 : (25007431820538243168399276532074818456022864962420029439477718294629633003317608144153770215048661625403912431909900330149905855079700921302865584484049238523656933272009 : Int) * 1099511627776 < ((3903310709580 : Int)+1) * 7044266806638838723461500304876498630473140625259622847639465233804078754389497213454159932125527724242719516056381429816313796346323342213421885030400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1987644722328763479993788681501917838252832542053975208576168204840047800152877485532904079855898602973845046464358094492171918574655710738598399383078213905170632278015 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogP6) / ((1 : Rat) - (q11EdgeS001G029082F03LogY ^ 2))))) + ((q11EdgeS001G029082F03LogK : Rat) * L2.lo))) = N3.frac (3903310709580) 1099511627776 := root129_rdn_cert (3903310709580 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7044266806638838723461500304876498630473140625259622847639465233804078754389497213454159932125527724242719516056381429816313796346323342213421885030400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3903310709582 : Int)-1) * 7044266806638838723461500304876498630473140625259622847639465233804078754389497213454159932125527724242719516056381429816313796346323342213421885030400000000000000000000 < (25007431820544131953836447115188042302990266661846340631169214264293412736619326484581137093049105818775615143844839485303055719227047878655564403019975455544477460665911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4487143339318268134610061008686645907239271197789125212989801786451439621014586042282695025312260013364728043493667607830543472132074004369677613013137144118816523943935 rfl
  have hInt118 : (25007431820544131953836447115188042302990266661846340631169214264293412736619326484581137093049105818775615143844839485303055719227047878655564403019975455544477460665911 : Int) * 1099511627776 ≤ (3903310709582 : Int) * 7044266806638838723461500304876498630473140625259622847639465233804078754389497213454159932125527724242719516056381429816313796346323342213421885030400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2557123467320570588851439296189852723233869427470497634649663447352639133374911171171464906813267710877991472562713821985770324214249337843744272017262855881183476056064 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogP6) / ((1 : Rat) - (q11EdgeS001G029082F03LogY ^ 2))))) + ((q11EdgeS001G029082F03LogUp - q11EdgeS001G029082F03LogDown) / q11EdgeS001G029082F03LogDown)) + ((q11EdgeS001G029082F03LogK : Rat) * L2.hi))) = N3.frac (3903310709582) 1099511627776 := root129_rup_cert (3903310709582 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G029082F03LogPositive.lo = N3.frac (975827677395) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G029082F03LogPositive.hi = N3.frac (1951655354791) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3903310709580 : Int) * 274877906944 = (975827677395 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogP6) / ((1 : Rat) - (q11EdgeS001G029082F03LogY ^ 2))))) + ((q11EdgeS001G029082F03LogK : Rat) * L2.lo))) = q11EdgeS001G029082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3903310709582 : Int) * 549755813888 = (1951655354791 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082F03LogY * q11EdgeS001G029082F03LogP6) / ((1 : Rat) - (q11EdgeS001G029082F03LogY ^ 2))))) + ((q11EdgeS001G029082F03LogUp - q11EdgeS001G029082F03LogDown) / q11EdgeS001G029082F03LogDown)) + ((q11EdgeS001G029082F03LogK : Rat) * L2.hi))) = q11EdgeS001G029082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G029082F03LogValue : QI := ⟨((975827677395 : Rat) / 274877906944), ((1951655354791 : Rat) / 549755813888)⟩
theorem q11EdgeS001G029082F03LogValue_exact : logI q11EdgeS001G029082F03LogArgument = q11EdgeS001G029082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G029082F03LogArgument q11EdgeS001G029082F03LogK q11EdgeS001G029082F03LogPositive q11EdgeS001G029082F03LogValue q11EdgeS001G029082F03LogK_exact q11EdgeS001G029082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F03LogArgument = N3.frac (5470817935561670273821511175527704340121) (157140923661208226299241533278025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (157140923661208226299241533278025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157140923661208226299241533278024999999 rfl
  have hInt7 : (0 : Int) * 157140923661208226299241533278025000000 < (5470817935561670273821511175527704340121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5470817935561670273821511175527704340120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G029082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082F03LogPositive.lo = N3.frac (975827677395) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G029082F03LogPositive.hi = N3.frac (1951655354791) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G029082F03LogValue.lo = N3.frac (975827677395) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G029082F03LogValue.hi = N3.frac (1951655354791) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (975827677395 : Int) * 274877906944 = (975827677395 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G029082F03LogPositive.lo = q11EdgeS001G029082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1951655354791 : Int) * 549755813888 = (1951655354791 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G029082F03LogPositive.hi = q11EdgeS001G029082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G029082F03AtanMagnitude : Rat := ((24649735652624176663 : Rat) / 509108792500000000)
def q11EdgeS001G029082F03AtanReduced : Rat := ((509108792500000000 : Rat) / 24649735652624176663)
def q11EdgeS001G029082F03AtanRatio : Rat := ((509108792500000000 : Rat) / 24649735652624176663)
def q11EdgeS001G029082F03AtanDown : Rat := ((5677251929 : Rat) / 274877906944)
def q11EdgeS001G029082F03AtanUp : Rat := ((22709007717 : Rat) / 1099511627776)
def q11EdgeS001G029082F03AtanIndex : Nat := 0
theorem q11EdgeS001G029082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G029082F03AtanArgument = q11EdgeS001G029082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G029082F03AtanArgument = N3.frac (24649735652624176663) (509108792500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (509108792500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 509108792499999999 rfl
  have hInt5 : (0 : Int) * 509108792500000000 ≤ (24649735652624176663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24649735652624176663 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G029082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G029082F03AtanMagnitude = N3.frac (24649735652624176663) (509108792500000000) := rfl
  have hInt8 : (509108792500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (509108792500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24649735652624176663 : Int) * 509108792500000000 = (24649735652624176663 : Int) * 509108792500000000 := rfl
  have hBridge11 : q11EdgeS001G029082F03AtanArgument = q11EdgeS001G029082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G029082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G029082F03AtanMagnitude = q11EdgeS001G029082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G029082F03AtanMagnitude = N3.frac (24649735652624176663) (509108792500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (509108792500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 509108792499999999 rfl
  have hInt5 : (1 : Int) * 509108792500000000 < (24649735652624176663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24140626860124176662 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G029082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (509108792500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24649735652624176663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24649735652624176663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 509108792500000000 * (24649735652624176663 : Int) = (509108792500000000 : Int) * 1 * (24649735652624176663 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G029082F03AtanMagnitude) = N3.frac (509108792500000000) (24649735652624176663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G029082F03AtanReduced = N3.frac (509108792500000000) (24649735652624176663) := rfl
  have hInt14 : (24649735652624176663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24649735652624176663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (509108792500000000 : Int) * 24649735652624176663 = (509108792500000000 : Int) * 24649735652624176663 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G029082F03AtanMagnitude) = q11EdgeS001G029082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G029082F03AtanIndex_exact : atIdx q11EdgeS001G029082F03AtanReduced = q11EdgeS001G029082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G029082F03AtanReduced = N3.frac (509108792500000000) (24649735652624176663) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24649735652624176663 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24649735652624176662 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (509108792500000000 : Int) * 8 < (1 : Int) * 24649735652624176663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20576865312624176662 rfl
  have hBridge13 : q11EdgeS001G029082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G029082F03AtanIndex]
theorem q11EdgeS001G029082F03AtanRatio_exact : (q11EdgeS001G029082F03AtanReduced - (q11EdgeS001G029082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G029082F03AtanReduced * ((q11EdgeS001G029082F03AtanIndex : Rat) / 4)) = q11EdgeS001G029082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G029082F03AtanReduced = N3.frac (509108792500000000) (24649735652624176663) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G029082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G029082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G029082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G029082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24649735652624176663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24649735652624176663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((509108792500000000 : Int) * 1 - (0 : Int) * 24649735652624176663) * (24649735652624176663 : Int) = (509108792500000000 : Int) * 24649735652624176663 * 1 := rfl
  have hBridge16 : (q11EdgeS001G029082F03AtanReduced - ((q11EdgeS001G029082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (509108792500000000) (24649735652624176663) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24649735652624176663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (509108792500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24649735652624176663 * 1 := rfl
  have hBridge22 : (q11EdgeS001G029082F03AtanReduced * ((q11EdgeS001G029082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G029082F03AtanReduced * ((q11EdgeS001G029082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24649735652624176663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24649735652624176663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (509108792500000000 : Int) * 1 * (24649735652624176663 : Int) = (509108792500000000 : Int) * 24649735652624176663 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082F03AtanReduced - ((q11EdgeS001G029082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082F03AtanReduced * ((q11EdgeS001G029082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (509108792500000000) (24649735652624176663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G029082F03AtanRatio = N3.frac (509108792500000000) (24649735652624176663) := rfl
  have hInt35 : (24649735652624176663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24649735652624176663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (509108792500000000 : Int) * 24649735652624176663 = (509108792500000000 : Int) * 24649735652624176663 := rfl
  have hBridge38 : ((q11EdgeS001G029082F03AtanReduced - ((q11EdgeS001G029082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082F03AtanReduced * ((q11EdgeS001G029082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G029082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G029082F03AtanDown_exact : rdn q11EdgeS001G029082F03AtanRatio = q11EdgeS001G029082F03AtanDown := by
  have hBridge1 : q11EdgeS001G029082F03AtanRatio = N3.frac (509108792500000000) (24649735652624176663) := rfl
  have hInt2 : 0 < (24649735652624176663 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22709007716 : Int) * 24649735652624176663 ≤ (509108792500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23946096991785868292 rfl
  have hInt4 : (509108792500000000 : Int) * 1099511627776 < ((22709007716 : Int)+1) * 24649735652624176663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 703638660838308370 rfl
  have hBridge5 : (rdn q11EdgeS001G029082F03AtanRatio) = N3.frac (22709007716) 1099511627776 := root129_rdn_cert (22709007716 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082F03AtanDown = N3.frac (5677251929) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22709007716 : Int) * 274877906944 = (5677251929 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G029082F03AtanRatio) = q11EdgeS001G029082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G029082F03AtanUp_exact : rup q11EdgeS001G029082F03AtanRatio = q11EdgeS001G029082F03AtanUp := by
  have hBridge1 : q11EdgeS001G029082F03AtanRatio = N3.frac (509108792500000000) (24649735652624176663) := rfl
  have hInt2 : 0 < (24649735652624176663 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22709007717 : Int)-1) * 24649735652624176663 < (509108792500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23946096991785868291 rfl
  have hInt4 : (509108792500000000 : Int) * 1099511627776 ≤ (22709007717 : Int) * 24649735652624176663 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 703638660838308371 rfl
  have hBridge5 : (rup q11EdgeS001G029082F03AtanRatio) = N3.frac (22709007717) 1099511627776 := root129_rup_cert (22709007717 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082F03AtanUp = N3.frac (22709007717) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22709007717 : Int) * 1099511627776 = (22709007717 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G029082F03AtanRatio) = q11EdgeS001G029082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G029082F03AtanH0 : Rat := ((8531783952767936407065272310306172725364176088745326307888173800541089672789780118441652300473243907750483921852257333 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G029082F03AtanH1 : Rat := ((37634792847084863371614303664893789422660269090745758962130212678695818985516595411383413858427 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G029082F03AtanH2 : Rat := ((298840835110942863602709061148642754194104085438507692448427434748747733 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G029082F03AtanH3 : Rat := ((565002632132839666638137505128287754603016930655 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G029082F03AtanH4 : Rat := ((830846420279869549621127 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G029082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082F03AtanP1 : Rat := ((32231189465334221041 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G029082F03AtanP2 : Rat := ((1038849574350271669616432769834247123681 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G029082F03AtanP3 : Rat := ((33483357456865415843810883178014367920034114691792919571921 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G029082F03AtanP4 : Rat := ((1079208438127740625653290095219778781705722870253908477835896868748021710989761 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G029082F03AtanP5 : Rat := ((34784171641882632145455870022520414649243373294148735259252314380598763989486063649005464061761201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G029082F03AtanP6 : Rat := ((1121135226584224848029560278007743625688612149967250832115809228548003595683887574552023716242636595830357381891630241 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G029082F03AtanH6_exact : hsum (-q11EdgeS001G029082F03AtanDown ^ 2) 6 0 = q11EdgeS001G029082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G029082F03AtanDown = N3.frac (5677251929) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5677251929 : Int) * (5677251929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (32231189465334221041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F03AtanDown ^ 2) = (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) := pow_two q11EdgeS001G029082F03AtanDown
  have hBridge8 : (q11EdgeS001G029082F03AtanDown ^ 2) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F03AtanDown ^ 2)) = N3.frac (-32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G029082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G029082F03AtanH5_exact : hsum (-q11EdgeS001G029082F03AtanDown ^ 2) 5 1 = q11EdgeS001G029082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G029082F03AtanDown = N3.frac (5677251929) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5677251929 : Int) * (5677251929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (32231189465334221041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F03AtanDown ^ 2) = (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) := pow_two q11EdgeS001G029082F03AtanDown
  have hBridge8 : (q11EdgeS001G029082F03AtanDown ^ 2) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F03AtanDown ^ 2)) = N3.frac (-32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-32231189465334221041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F03AtanDown ^ 2)) * q11EdgeS001G029082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082F03AtanDown ^ 2)) * q11EdgeS001G029082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082F03AtanDown ^ 2)) * q11EdgeS001G029082F03AtanH6)) = q11EdgeS001G029082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F03AtanDown ^ 2) 5 0 q11EdgeS001G029082F03AtanH6 q11EdgeS001G029082F03AtanH5 q11EdgeS001G029082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ea087b92cb5ad9ed : q11EdgeS001G029082F03AtanH4 = N3.frac (830846420279869549621127) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G029082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F03AtanH4_exact : hsum (-q11EdgeS001G029082F03AtanDown ^ 2) 4 2 = q11EdgeS001G029082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G029082F03AtanDown = N3.frac (5677251929) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5677251929 : Int) * (5677251929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (32231189465334221041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F03AtanDown ^ 2) = (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) := pow_two q11EdgeS001G029082F03AtanDown
  have hBridge8 : (q11EdgeS001G029082F03AtanDown ^ 2) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F03AtanDown ^ 2)) = N3.frac (-32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F03AtanH4 = N3.frac (830846420279869549621127) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ea087b92cb5ad9ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-32231189465334221041 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-32231189465334221041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F03AtanDown ^ 2)) * q11EdgeS001G029082F03AtanH5) = N3.frac (-32231189465334221041) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-32231189465334221041 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830846420279869549621127 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082F03AtanDown ^ 2)) * q11EdgeS001G029082F03AtanH5)) = N3.frac (830846420279869549621127) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830846420279869549621127 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830846420279869549621127 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082F03AtanDown ^ 2)) * q11EdgeS001G029082F03AtanH5)) = q11EdgeS001G029082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F03AtanDown ^ 2) 4 1 q11EdgeS001G029082F03AtanH5 q11EdgeS001G029082F03AtanH4 q11EdgeS001G029082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_535b70b0d6f18f0f : q11EdgeS001G029082F03AtanH3 = N3.frac (565002632132839666638137505128287754603016930655) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G029082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F03AtanH3_exact : hsum (-q11EdgeS001G029082F03AtanDown ^ 2) 3 3 = q11EdgeS001G029082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G029082F03AtanDown = N3.frac (5677251929) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5677251929 : Int) * (5677251929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (32231189465334221041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F03AtanDown ^ 2) = (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) := pow_two q11EdgeS001G029082F03AtanDown
  have hBridge8 : (q11EdgeS001G029082F03AtanDown ^ 2) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F03AtanDown ^ 2)) = N3.frac (-32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F03AtanH3 = N3.frac (565002632132839666638137505128287754603016930655) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_535b70b0d6f18f0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F03AtanH4 = N3.frac (830846420279869549621127) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ea087b92cb5ad9ed
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-32231189465334221041 : Int) * (830846420279869549621127 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-26779168388635180134819824816045629221533207 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F03AtanDown ^ 2)) * q11EdgeS001G029082F03AtanH4) = N3.frac (-26779168388635180134819824816045629221533207) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-26779168388635180134819824816045629221533207 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565002632132839666638137505128287754603016930655 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082F03AtanDown ^ 2)) * q11EdgeS001G029082F03AtanH4)) = N3.frac (565002632132839666638137505128287754603016930655) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565002632132839666638137505128287754603016930655 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565002632132839666638137505128287754603016930655 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082F03AtanDown ^ 2)) * q11EdgeS001G029082F03AtanH4)) = q11EdgeS001G029082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F03AtanDown ^ 2) 3 2 q11EdgeS001G029082F03AtanH4 q11EdgeS001G029082F03AtanH3 q11EdgeS001G029082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d86a2fabb9edab81 : q11EdgeS001G029082F03AtanH2 = N3.frac (298840835110942863602709061148642754194104085438507692448427434748747733) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G029082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F03AtanH2_exact : hsum (-q11EdgeS001G029082F03AtanDown ^ 2) 2 4 = q11EdgeS001G029082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G029082F03AtanDown = N3.frac (5677251929) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5677251929 : Int) * (5677251929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (32231189465334221041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F03AtanDown ^ 2) = (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) := pow_two q11EdgeS001G029082F03AtanDown
  have hBridge8 : (q11EdgeS001G029082F03AtanDown ^ 2) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F03AtanDown ^ 2)) = N3.frac (-32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F03AtanH2 = N3.frac (298840835110942863602709061148642754194104085438507692448427434748747733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d86a2fabb9edab81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F03AtanH3 = N3.frac (565002632132839666638137505128287754603016930655) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_535b70b0d6f18f0f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-32231189465334221041 : Int) * (565002632132839666638137505128287754603016930655 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-18210706884686088111760427246182143036914383724435044409879138911855 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F03AtanDown ^ 2)) * q11EdgeS001G029082F03AtanH3) = N3.frac (-18210706884686088111760427246182143036914383724435044409879138911855) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-18210706884686088111760427246182143036914383724435044409879138911855 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298840835110942863602709061148642754194104085438507692448427434748747733 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082F03AtanDown ^ 2)) * q11EdgeS001G029082F03AtanH3)) = N3.frac (298840835110942863602709061148642754194104085438507692448427434748747733) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298840835110942863602709061148642754194104085438507692448427434748747733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298840835110942863602709061148642754194104085438507692448427434748747733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082F03AtanDown ^ 2)) * q11EdgeS001G029082F03AtanH3)) = q11EdgeS001G029082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F03AtanDown ^ 2) 2 3 q11EdgeS001G029082F03AtanH3 q11EdgeS001G029082F03AtanH2 q11EdgeS001G029082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e0f4b8e5220feb0d : q11EdgeS001G029082F03AtanH1 = N3.frac (37634792847084863371614303664893789422660269090745758962130212678695818985516595411383413858427) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G029082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F03AtanH1_exact : hsum (-q11EdgeS001G029082F03AtanDown ^ 2) 1 5 = q11EdgeS001G029082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G029082F03AtanDown = N3.frac (5677251929) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5677251929 : Int) * (5677251929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (32231189465334221041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F03AtanDown ^ 2) = (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) := pow_two q11EdgeS001G029082F03AtanDown
  have hBridge8 : (q11EdgeS001G029082F03AtanDown ^ 2) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F03AtanDown ^ 2)) = N3.frac (-32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F03AtanH1 = N3.frac (37634792847084863371614303664893789422660269090745758962130212678695818985516595411383413858427) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e0f4b8e5220feb0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F03AtanH2 = N3.frac (298840835110942863602709061148642754194104085438507692448427434748747733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d86a2fabb9edab81
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-32231189465334221041 : Int) * (298840835110942863602709061148642754194104085438507692448427434748747733 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-9631995576439502626572656911518993570866824200742949625662825373147434109866918885769650053 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F03AtanDown ^ 2)) * q11EdgeS001G029082F03AtanH2) = N3.frac (-9631995576439502626572656911518993570866824200742949625662825373147434109866918885769650053) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-9631995576439502626572656911518993570866824200742949625662825373147434109866918885769650053 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37634792847084863371614303664893789422660269090745758962130212678695818985516595411383413858427 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082F03AtanDown ^ 2)) * q11EdgeS001G029082F03AtanH2)) = N3.frac (37634792847084863371614303664893789422660269090745758962130212678695818985516595411383413858427) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37634792847084863371614303664893789422660269090745758962130212678695818985516595411383413858427 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37634792847084863371614303664893789422660269090745758962130212678695818985516595411383413858427 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082F03AtanDown ^ 2)) * q11EdgeS001G029082F03AtanH2)) = q11EdgeS001G029082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F03AtanDown ^ 2) 1 4 q11EdgeS001G029082F03AtanH2 q11EdgeS001G029082F03AtanH1 q11EdgeS001G029082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b472441488572eed : q11EdgeS001G029082F03AtanH0 = N3.frac (8531783952767936407065272310306172725364176088745326307888173800541089672789780118441652300473243907750483921852257333) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G029082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F03AtanH0_exact : hsum (-q11EdgeS001G029082F03AtanDown ^ 2) 0 6 = q11EdgeS001G029082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G029082F03AtanDown = N3.frac (5677251929) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5677251929 : Int) * (5677251929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (32231189465334221041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F03AtanDown ^ 2) = (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) := pow_two q11EdgeS001G029082F03AtanDown
  have hBridge8 : (q11EdgeS001G029082F03AtanDown ^ 2) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F03AtanDown ^ 2)) = N3.frac (-32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F03AtanH0 = N3.frac (8531783952767936407065272310306172725364176088745326307888173800541089672789780118441652300473243907750483921852257333) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b472441488572eed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F03AtanH1 = N3.frac (37634792847084863371614303664893789422660269090745758962130212678695818985516595411383413858427) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e0f4b8e5220feb0d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-32231189465334221041 : Int) * (37634792847084863371614303664893789422660269090745758962130212678695818985516595411383413858427 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-1213014138742997343907311381178639298404947014846986139378489815874448350084554592749735350270635711701452298562507 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F03AtanDown ^ 2)) * q11EdgeS001G029082F03AtanH1) = N3.frac (-1213014138742997343907311381178639298404947014846986139378489815874448350084554592749735350270635711701452298562507) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-1213014138742997343907311381178639298404947014846986139378489815874448350084554592749735350270635711701452298562507 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8531783952767936407065272310306172725364176088745326307888173800541089672789780118441652300473243907750483921852257333 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082F03AtanDown ^ 2)) * q11EdgeS001G029082F03AtanH1)) = N3.frac (8531783952767936407065272310306172725364176088745326307888173800541089672789780118441652300473243907750483921852257333) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8531783952767936407065272310306172725364176088745326307888173800541089672789780118441652300473243907750483921852257333 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8531783952767936407065272310306172725364176088745326307888173800541089672789780118441652300473243907750483921852257333 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082F03AtanDown ^ 2)) * q11EdgeS001G029082F03AtanH1)) = q11EdgeS001G029082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F03AtanDown ^ 2) 0 5 q11EdgeS001G029082F03AtanH1 q11EdgeS001G029082F03AtanH0 q11EdgeS001G029082F03AtanH1_exact hBridge33
theorem q11EdgeS001G029082F03AtanP0_exact : (q11EdgeS001G029082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G029082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G029082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b838b967a7bc2135 : q11EdgeS001G029082F03AtanP1 = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G029082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F03AtanP1_exact : (q11EdgeS001G029082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G029082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G029082F03AtanP1 = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b838b967a7bc2135
  have hBridge2 : q11EdgeS001G029082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082F03AtanDown = N3.frac (5677251929) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5677251929 : Int) * (5677251929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (32231189465334221041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F03AtanDown ^ 2) = (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) := pow_two q11EdgeS001G029082F03AtanDown
  have hBridge10 : (q11EdgeS001G029082F03AtanDown ^ 2) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (32231189465334221041 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (32231189465334221041 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F03AtanP0 * (q11EdgeS001G029082F03AtanDown ^ 2)) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32231189465334221041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (32231189465334221041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F03AtanP0 * (q11EdgeS001G029082F03AtanDown ^ 2)) = q11EdgeS001G029082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F03AtanDown ^ 2) 0 q11EdgeS001G029082F03AtanP0 q11EdgeS001G029082F03AtanP1 q11EdgeS001G029082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fc5fc9ca72c0e65f : q11EdgeS001G029082F03AtanP2 = N3.frac (1038849574350271669616432769834247123681) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G029082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F03AtanP2_exact : (q11EdgeS001G029082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G029082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G029082F03AtanP2 = N3.frac (1038849574350271669616432769834247123681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fc5fc9ca72c0e65f
  have hBridge2 : q11EdgeS001G029082F03AtanP1 = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b838b967a7bc2135
  have hBridge3 : q11EdgeS001G029082F03AtanDown = N3.frac (5677251929) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5677251929 : Int) * (5677251929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (32231189465334221041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F03AtanDown ^ 2) = (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) := pow_two q11EdgeS001G029082F03AtanDown
  have hBridge10 : (q11EdgeS001G029082F03AtanDown ^ 2) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32231189465334221041 : Int) * (32231189465334221041 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1038849574350271669616432769834247123681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F03AtanP1 * (q11EdgeS001G029082F03AtanDown ^ 2)) = N3.frac (1038849574350271669616432769834247123681) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1038849574350271669616432769834247123681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1038849574350271669616432769834247123681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F03AtanP1 * (q11EdgeS001G029082F03AtanDown ^ 2)) = q11EdgeS001G029082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F03AtanDown ^ 2) 1 q11EdgeS001G029082F03AtanP1 q11EdgeS001G029082F03AtanP2 q11EdgeS001G029082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_941caea23de44fb8 : q11EdgeS001G029082F03AtanP3 = N3.frac (33483357456865415843810883178014367920034114691792919571921) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G029082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F03AtanP3_exact : (q11EdgeS001G029082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G029082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G029082F03AtanP3 = N3.frac (33483357456865415843810883178014367920034114691792919571921) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_941caea23de44fb8
  have hBridge2 : q11EdgeS001G029082F03AtanP2 = N3.frac (1038849574350271669616432769834247123681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fc5fc9ca72c0e65f
  have hBridge3 : q11EdgeS001G029082F03AtanDown = N3.frac (5677251929) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5677251929 : Int) * (5677251929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (32231189465334221041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F03AtanDown ^ 2) = (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) := pow_two q11EdgeS001G029082F03AtanDown
  have hBridge10 : (q11EdgeS001G029082F03AtanDown ^ 2) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1038849574350271669616432769834247123681 : Int) * (32231189465334221041 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (33483357456865415843810883178014367920034114691792919571921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F03AtanP2 * (q11EdgeS001G029082F03AtanDown ^ 2)) = N3.frac (33483357456865415843810883178014367920034114691792919571921) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33483357456865415843810883178014367920034114691792919571921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (33483357456865415843810883178014367920034114691792919571921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F03AtanP2 * (q11EdgeS001G029082F03AtanDown ^ 2)) = q11EdgeS001G029082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F03AtanDown ^ 2) 2 q11EdgeS001G029082F03AtanP2 q11EdgeS001G029082F03AtanP3 q11EdgeS001G029082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_45f202b3944917cc : q11EdgeS001G029082F03AtanP4 = N3.frac (1079208438127740625653290095219778781705722870253908477835896868748021710989761) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G029082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F03AtanP4_exact : (q11EdgeS001G029082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G029082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G029082F03AtanP4 = N3.frac (1079208438127740625653290095219778781705722870253908477835896868748021710989761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_45f202b3944917cc
  have hBridge2 : q11EdgeS001G029082F03AtanP3 = N3.frac (33483357456865415843810883178014367920034114691792919571921) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_941caea23de44fb8
  have hBridge3 : q11EdgeS001G029082F03AtanDown = N3.frac (5677251929) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5677251929 : Int) * (5677251929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (32231189465334221041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F03AtanDown ^ 2) = (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) := pow_two q11EdgeS001G029082F03AtanDown
  have hBridge10 : (q11EdgeS001G029082F03AtanDown ^ 2) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33483357456865415843810883178014367920034114691792919571921 : Int) * (32231189465334221041 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1079208438127740625653290095219778781705722870253908477835896868748021710989761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F03AtanP3 * (q11EdgeS001G029082F03AtanDown ^ 2)) = N3.frac (1079208438127740625653290095219778781705722870253908477835896868748021710989761) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1079208438127740625653290095219778781705722870253908477835896868748021710989761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1079208438127740625653290095219778781705722870253908477835896868748021710989761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F03AtanP3 * (q11EdgeS001G029082F03AtanDown ^ 2)) = q11EdgeS001G029082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F03AtanDown ^ 2) 3 q11EdgeS001G029082F03AtanP3 q11EdgeS001G029082F03AtanP4 q11EdgeS001G029082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_500d62df638a51d8 : q11EdgeS001G029082F03AtanP5 = N3.frac (34784171641882632145455870022520414649243373294148735259252314380598763989486063649005464061761201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G029082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F03AtanP5_exact : (q11EdgeS001G029082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G029082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G029082F03AtanP5 = N3.frac (34784171641882632145455870022520414649243373294148735259252314380598763989486063649005464061761201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_500d62df638a51d8
  have hBridge2 : q11EdgeS001G029082F03AtanP4 = N3.frac (1079208438127740625653290095219778781705722870253908477835896868748021710989761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_45f202b3944917cc
  have hBridge3 : q11EdgeS001G029082F03AtanDown = N3.frac (5677251929) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5677251929 : Int) * (5677251929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (32231189465334221041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F03AtanDown ^ 2) = (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) := pow_two q11EdgeS001G029082F03AtanDown
  have hBridge10 : (q11EdgeS001G029082F03AtanDown ^ 2) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1079208438127740625653290095219778781705722870253908477835896868748021710989761 : Int) * (32231189465334221041 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (34784171641882632145455870022520414649243373294148735259252314380598763989486063649005464061761201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F03AtanP4 * (q11EdgeS001G029082F03AtanDown ^ 2)) = N3.frac (34784171641882632145455870022520414649243373294148735259252314380598763989486063649005464061761201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34784171641882632145455870022520414649243373294148735259252314380598763989486063649005464061761201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (34784171641882632145455870022520414649243373294148735259252314380598763989486063649005464061761201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F03AtanP4 * (q11EdgeS001G029082F03AtanDown ^ 2)) = q11EdgeS001G029082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F03AtanDown ^ 2) 4 q11EdgeS001G029082F03AtanP4 q11EdgeS001G029082F03AtanP5 q11EdgeS001G029082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_da15a6e720bf2d88 : q11EdgeS001G029082F03AtanP6 = N3.frac (1121135226584224848029560278007743625688612149967250832115809228548003595683887574552023716242636595830357381891630241) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G029082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F03AtanP6_exact : (q11EdgeS001G029082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G029082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G029082F03AtanP6 = N3.frac (1121135226584224848029560278007743625688612149967250832115809228548003595683887574552023716242636595830357381891630241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_da15a6e720bf2d88
  have hBridge2 : q11EdgeS001G029082F03AtanP5 = N3.frac (34784171641882632145455870022520414649243373294148735259252314380598763989486063649005464061761201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_500d62df638a51d8
  have hBridge3 : q11EdgeS001G029082F03AtanDown = N3.frac (5677251929) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5677251929 : Int) * (5677251929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (32231189465334221041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F03AtanDown ^ 2) = (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanDown) := pow_two q11EdgeS001G029082F03AtanDown
  have hBridge10 : (q11EdgeS001G029082F03AtanDown ^ 2) = N3.frac (32231189465334221041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34784171641882632145455870022520414649243373294148735259252314380598763989486063649005464061761201 : Int) * (32231189465334221041 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1121135226584224848029560278007743625688612149967250832115809228548003595683887574552023716242636595830357381891630241 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F03AtanP5 * (q11EdgeS001G029082F03AtanDown ^ 2)) = N3.frac (1121135226584224848029560278007743625688612149967250832115809228548003595683887574552023716242636595830357381891630241) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1121135226584224848029560278007743625688612149967250832115809228548003595683887574552023716242636595830357381891630241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1121135226584224848029560278007743625688612149967250832115809228548003595683887574552023716242636595830357381891630241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F03AtanP5 * (q11EdgeS001G029082F03AtanDown ^ 2)) = q11EdgeS001G029082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F03AtanDown ^ 2) 5 q11EdgeS001G029082F03AtanP5 q11EdgeS001G029082F03AtanP6 q11EdgeS001G029082F03AtanP5_exact hBridge19
def q11EdgeS001G029082F03AtanSeries : QI := ⟨((47577436550114109808975067899200351387969697272675151777103469245169403442355207418314365044476368036351290142302066307036106149055428923743475519929791 : Rat) / (45045 * 2 ^ 494)), ((47577436552209498630516496314022806345468025466528352167718560156856125383438141197573316825784056030204417983306350708037245344431965432947452994699841 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G029082F03AtanShifted : QI := ⟨((47577436550114109808975067899200351387969697272675151777103469245169403442355207418314365044476368036351290142302066307036106149055428923743475519929791 : Rat) / (45045 * 2 ^ 494)), ((47577436552209498630516496314022806345468025466528352167718560156856125383438141197573316825784056030204417983306350708037245344431965432947452994699841 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G029082F03AtanPositive : QI := ⟨((68118802858967650350146481548117555666918866190153792810482929771151357745321683731508662462278811314384247514321483522292348281310103883255243518389868622253790258563 : Rat) / (859165191650390625 * 2 ^ 494)), ((68118802859007616720405975381364992449622746754686847890675423872427755292876856788901505425109752651203832089130669970585790221241236692650469017957505540575172041341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G029082F03AtanValue : QI := ⟨((426100761669 : Rat) / 274877906944), ((852201523339 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d10f0480c2d3a402 : q11EdgeS001G029082F03AtanSeries.lo = N3.frac (47577436550114109808975067899200351387969697272675151777103469245169403442355207418314365044476368036351290142302066307036106149055428923743475519929791) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G029082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2245aa20380adabd : q11EdgeS001G029082F03AtanSeries.hi = N3.frac (47577436552209498630516496314022806345468025466528352167718560156856125383438141197573316825784056030204417983306350708037245344431965432947452994699841) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G029082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F03AtanSeries_exact : atser q11EdgeS001G029082F03AtanRatio = q11EdgeS001G029082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G029082F03AtanRatio q11EdgeS001G029082F03AtanDown q11EdgeS001G029082F03AtanUp q11EdgeS001G029082F03AtanH0 q11EdgeS001G029082F03AtanP6 q11EdgeS001G029082F03AtanSeries
    q11EdgeS001G029082F03AtanDown_exact q11EdgeS001G029082F03AtanUp_exact q11EdgeS001G029082F03AtanH0_exact q11EdgeS001G029082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F03AtanDown = N3.frac (5677251929) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G029082F03AtanUp = N3.frac (22709007717) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G029082F03AtanH0 = N3.frac (8531783952767936407065272310306172725364176088745326307888173800541089672789780118441652300473243907750483921852257333) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b472441488572eed
  have hBridge7 : q11EdgeS001G029082F03AtanP6 = N3.frac (1121135226584224848029560278007743625688612149967250832115809228548003595683887574552023716242636595830357381891630241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_da15a6e720bf2d88
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (5677251929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5677251929 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G029082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5677251929 : Int) * (8531783952767936407065272310306172725364176088745326307888173800541089672789780118441652300473243907750483921852257333 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (48437086903663011856360646452596005685680955927325078971192582625409162588607757988908718996809011588163932896019213196778645357 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanH0) = N3.frac (48437086903663011856360646452596005685680955927325078971192582625409162588607757988908718996809011588163932896019213196778645357) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5677251929 : Int) * (1121135226584224848029560278007743625688612149967250832115809228548003595683887574552023716242636595830357381891630241 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (6364967127795142599445552937341238775878127281734412073456333094170155282695286806844607953892257245723889803103647454671984889 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanP6) = N3.frac (6364967127795142599445552937341238775878127281734412073456333094170155282695286806844607953892257245723889803103647454671984889) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6364967127795142599445552937341238775878127281734412073456333094170155282695286806844607953892257245723889803103647454671984889 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (6364967127795142599445552937341238775878127281734412073456333094170155282695286806844607953892257245723889803103647454671984889 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanP6) / (13 : Rat)) = N3.frac (6364967127795142599445552937341238775878127281734412073456333094170155282695286806844607953892257245723889803103647454671984889) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((48437086903663011856360646452596005685680955927325078971192582625409162588607757988908718996809011588163932896019213196778645357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (6364967127795142599445552937341238775878127281734412073456333094170155282695286806844607953892257245723889803103647454671984889 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (47577436550114109808975067899200351387969697272675151777103469245169403442355207418314365044476368036351290142302066307036106149055428923743475519929791 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanH0) - ((q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanP6) / (13 : Rat))) = N3.frac (47577436550114109808975067899200351387969697272675151777103469245169403442355207418314365044476368036351290142302066307036106149055428923743475519929791) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((48437086903663011856360646452596005685680955927325078971192582625409162588607757988908718996809011588163932896019213196778645357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (6364967127795142599445552937341238775878127281734412073456333094170155282695286806844607953892257245723889803103647454671984889 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (47577436550114109809019177121395971726183854954530926561820304667231822918024259806656964220585446373922723275422539649748972705390937200604352375210561 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanH0) + ((q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanP6) / (13 : Rat))) = N3.frac (47577436550114109809019177121395971726183854954530926561820304667231822918024259806656964220585446373922723275422539649748972705390937200604352375210561) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22709007717 : Int) * 274877906944 - (5677251929 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G029082F03AtanUp - q11EdgeS001G029082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((47577436550114109809019177121395971726183854954530926561820304667231822918024259806656964220585446373922723275422539649748972705390937200604352375210561 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (47577436552209498630516496314022806345468025466528352167718560156856125383438141197573316825784056030204417983306350708037245344431965432947452994699841 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanH0) + ((q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G029082F03AtanUp - q11EdgeS001G029082F03AtanDown)) = N3.frac (47577436552209498630516496314022806345468025466528352167718560156856125383438141197573316825784056030204417983306350708037245344431965432947452994699841) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G029082F03AtanSeries.lo = N3.frac (47577436550114109808975067899200351387969697272675151777103469245169403442355207418314365044476368036351290142302066307036106149055428923743475519929791) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d10f0480c2d3a402
  have hBridge52 : q11EdgeS001G029082F03AtanSeries.hi = N3.frac (47577436552209498630516496314022806345468025466528352167718560156856125383438141197573316825784056030204417983306350708037245344431965432947452994699841) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2245aa20380adabd
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (47577436550114109808975067899200351387969697272675151777103469245169403442355207418314365044476368036351290142302066307036106149055428923743475519929791 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (47577436550114109808975067899200351387969697272675151777103469245169403442355207418314365044476368036351290142302066307036106149055428923743475519929791 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanH0) - ((q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanP6) / (13 : Rat))) = q11EdgeS001G029082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (47577436552209498630516496314022806345468025466528352167718560156856125383438141197573316825784056030204417983306350708037245344431965432947452994699841 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (47577436552209498630516496314022806345468025466528352167718560156856125383438141197573316825784056030204417983306350708037245344431965432947452994699841 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanH0) + ((q11EdgeS001G029082F03AtanDown * q11EdgeS001G029082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G029082F03AtanUp - q11EdgeS001G029082F03AtanDown)) = q11EdgeS001G029082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bae9348ec00da562 : q11EdgeS001G029082F03AtanShifted.lo = N3.frac (47577436550114109808975067899200351387969697272675151777103469245169403442355207418314365044476368036351290142302066307036106149055428923743475519929791) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G029082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e8b45b8370085ed : q11EdgeS001G029082F03AtanShifted.hi = N3.frac (47577436552209498630516496314022806345468025466528352167718560156856125383438141197573316825784056030204417983306350708037245344431965432947452994699841) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G029082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F03AtanShifted_exact : atanS q11EdgeS001G029082F03AtanReduced = q11EdgeS001G029082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G029082F03AtanReduced q11EdgeS001G029082F03AtanRatio q11EdgeS001G029082F03AtanIndex q11EdgeS001G029082F03AtanSeries q11EdgeS001G029082F03AtanShifted
    q11EdgeS001G029082F03AtanIndex_exact q11EdgeS001G029082F03AtanRatio_exact q11EdgeS001G029082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F03AtanSeries.lo = N3.frac (47577436550114109808975067899200351387969697272675151777103469245169403442355207418314365044476368036351290142302066307036106149055428923743475519929791) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d10f0480c2d3a402
  have hBridge5 : q11EdgeS001G029082F03AtanSeries.hi = N3.frac (47577436552209498630516496314022806345468025466528352167718560156856125383438141197573316825784056030204417983306350708037245344431965432947452994699841) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2245aa20380adabd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (47577436550114109808975067899200351387969697272675151777103469245169403442355207418314365044476368036351290142302066307036106149055428923743475519929791 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (47577436550114109808975067899200351387969697272675151777103469245169403442355207418314365044476368036351290142302066307036106149055428923743475519929791 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G029082F03AtanSeries.lo) = N3.frac (47577436550114109808975067899200351387969697272675151777103469245169403442355207418314365044476368036351290142302066307036106149055428923743475519929791) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (47577436552209498630516496314022806345468025466528352167718560156856125383438141197573316825784056030204417983306350708037245344431965432947452994699841 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (47577436552209498630516496314022806345468025466528352167718560156856125383438141197573316825784056030204417983306350708037245344431965432947452994699841 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G029082F03AtanSeries.hi) = N3.frac (47577436552209498630516496314022806345468025466528352167718560156856125383438141197573316825784056030204417983306350708037245344431965432947452994699841) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G029082F03AtanShifted.lo = N3.frac (47577436550114109808975067899200351387969697272675151777103469245169403442355207418314365044476368036351290142302066307036106149055428923743475519929791) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bae9348ec00da562
  have hBridge17 : q11EdgeS001G029082F03AtanShifted.hi = N3.frac (47577436552209498630516496314022806345468025466528352167718560156856125383438141197573316825784056030204417983306350708037245344431965432947452994699841) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e8b45b8370085ed
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (47577436550114109808975067899200351387969697272675151777103469245169403442355207418314365044476368036351290142302066307036106149055428923743475519929791 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (47577436550114109808975067899200351387969697272675151777103469245169403442355207418314365044476368036351290142302066307036106149055428923743475519929791 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G029082F03AtanSeries.lo) = q11EdgeS001G029082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (47577436552209498630516496314022806345468025466528352167718560156856125383438141197573316825784056030204417983306350708037245344431965432947452994699841 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (47577436552209498630516496314022806345468025466528352167718560156856125383438141197573316825784056030204417983306350708037245344431965432947452994699841 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G029082F03AtanSeries.hi) = q11EdgeS001G029082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G029082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_28a47cc83fca8dfd : q11EdgeS001G029082F03AtanPositive.lo = N3.frac (68118802858967650350146481548117555666918866190153792810482929771151357745321683731508662462278811314384247514321483522292348281310103883255243518389868622253790258563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G029082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff50046357846b05 : q11EdgeS001G029082F03AtanPositive.hi = N3.frac (68118802859007616720405975381364992449622746754686847890675423872427755292876856788901505425109752651203832089130669970585790221241236692650469017957505540575172041341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G029082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F03AtanPositive_exact : atanP q11EdgeS001G029082F03AtanMagnitude = q11EdgeS001G029082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G029082F03AtanMagnitude q11EdgeS001G029082F03AtanReduced q11EdgeS001G029082F03AtanShifted q11EdgeS001G029082F03AtanPositive
    q11EdgeS001G029082F03AtanReduced_exact q11EdgeS001G029082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F03AtanMagnitude = N3.frac (24649735652624176663) (509108792500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (509108792500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 509108792499999999 rfl
  have hInt7 : (1 : Int) * 509108792500000000 < (24649735652624176663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24140626860124176662 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G029082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G029082F03AtanShifted.lo = N3.frac (47577436550114109808975067899200351387969697272675151777103469245169403442355207418314365044476368036351290142302066307036106149055428923743475519929791) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bae9348ec00da562
  have hBridge24 : q11EdgeS001G029082F03AtanShifted.hi = N3.frac (47577436552209498630516496314022806345468025466528352167718560156856125383438141197573316825784056030204417983306350708037245344431965432947452994699841) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e8b45b8370085ed
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (47577436552209498630516496314022806345468025466528352167718560156856125383438141197573316825784056030204417983306350708037245344431965432947452994699841 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68118802858967650350146481548117555666918866190153792810482929771151357745321683731508662462278811314384247514321483522292348281310103883255243518389868622253790258563 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082F03AtanShifted.hi) = N3.frac (68118802858967650350146481548117555666918866190153792810482929771151357745321683731508662462278811314384247514321483522292348281310103883255243518389868622253790258563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (47577436550114109808975067899200351387969697272675151777103469245169403442355207418314365044476368036351290142302066307036106149055428923743475519929791 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68118802859007616720405975381364992449622746754686847890675423872427755292876856788901505425109752651203832089130669970585790221241236692650469017957505540575172041341 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082F03AtanShifted.lo) = N3.frac (68118802859007616720405975381364992449622746754686847890675423872427755292876856788901505425109752651203832089130669970585790221241236692650469017957505540575172041341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G029082F03AtanPositive.lo = N3.frac (68118802858967650350146481548117555666918866190153792810482929771151357745321683731508662462278811314384247514321483522292348281310103883255243518389868622253790258563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_28a47cc83fca8dfd
  have hBridge46 : q11EdgeS001G029082F03AtanPositive.hi = N3.frac (68118802859007616720405975381364992449622746754686847890675423872427755292876856788901505425109752651203832089130669970585790221241236692650469017957505540575172041341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ff50046357846b05
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68118802858967650350146481548117555666918866190153792810482929771151357745321683731508662462278811314384247514321483522292348281310103883255243518389868622253790258563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68118802858967650350146481548117555666918866190153792810482929771151357745321683731508662462278811314384247514321483522292348281310103883255243518389868622253790258563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082F03AtanShifted.hi) = q11EdgeS001G029082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68118802859007616720405975381364992449622746754686847890675423872427755292876856788901505425109752651203832089130669970585790221241236692650469017957505540575172041341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68118802859007616720405975381364992449622746754686847890675423872427755292876856788901505425109752651203832089130669970585790221241236692650469017957505540575172041341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082F03AtanShifted.lo) = q11EdgeS001G029082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G029082F03AtanValue_exact : atanI q11EdgeS001G029082F03AtanArgument = q11EdgeS001G029082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G029082F03AtanArgument q11EdgeS001G029082F03AtanMagnitude q11EdgeS001G029082F03AtanPositive q11EdgeS001G029082F03AtanValue
    q11EdgeS001G029082F03AtanMagnitude_exact q11EdgeS001G029082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F03AtanArgument = N3.frac (24649735652624176663) (509108792500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (509108792500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 509108792499999999 rfl
  have hInt7 : (0 : Int) * 509108792500000000 ≤ (24649735652624176663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24649735652624176663 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G029082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082F03AtanPositive.lo = N3.frac (68118802858967650350146481548117555666918866190153792810482929771151357745321683731508662462278811314384247514321483522292348281310103883255243518389868622253790258563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_28a47cc83fca8dfd
  have hBridge10 : q11EdgeS001G029082F03AtanPositive.hi = N3.frac (68118802859007616720405975381364992449622746754686847890675423872427755292876856788901505425109752651203832089130669970585790221241236692650469017957505540575172041341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ff50046357846b05
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1704403046676 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68118802858967650350146481548117555666918866190153792810482929771151357745321683731508662462278811314384247514321483522292348281310103883255243518389868622253790258563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28923723212587765659387867837022103114995263091909847374527095952419014626954827667178171062874154506890517271317890242228811851852860732483075255451384978296052645888 rfl
  have hInt13 : (68118802858967650350146481548117555666918866190153792810482929771151357745321683731508662462278811314384247514321483522292348281310103883255243518389868622253790258563 : Int) * 1099511627776 < ((1704403046676 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15019765365219693735169646917988264460768987950697535591238755687057507240275279319796575316030531693388984013795785172872892543295120771148750050148615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G029082F03AtanPositive.lo) = N3.frac (1704403046676) 1099511627776 := root129_rdn_cert (1704403046676 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1704403046678 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68118802859007616720405975381364992449622746754686847890675423872427755292876856788901505425109752651203832089130669970585790221241236692650469017957505540575172041341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28923723455094686376553478212411857640860216630017869120451311114625190263108157434798399028836386991160452347606619506554156054489214381046502223146226466087675887615 rfl
  have hInt17 : (68118802859007616720405975381364992449622746754686847890675423872427755292876856788901505425109752651203832089130669970585790221241236692650469017957505540575172041341 : Int) * 1099511627776 ≤ (1704403046678 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15019765122712773018004036542598509934904034412589513845314540524851331604121949552176347350068299209119048937507055908547548340658767122585323082453773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G029082F03AtanPositive.hi) = N3.frac (1704403046678) 1099511627776 := root129_rup_cert (1704403046678 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G029082F03AtanValue.lo = N3.frac (426100761669) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G029082F03AtanValue.hi = N3.frac (852201523339) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1704403046676 : Int) * 274877906944 = (426100761669 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G029082F03AtanPositive.lo) = q11EdgeS001G029082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1704403046678 : Int) * 549755813888 = (852201523339 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G029082F03AtanPositive.hi) = q11EdgeS001G029082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G029082F03 : EV := ⟨⟨((2617290130441 : Rat) / 549755813888), ((5234580260889 : Rat) / 1099511627776)⟩, ⟨((975827677395 : Rat) / 549755813888), ((1951655354791 : Rat) / 1099511627776)⟩, ⟨((426100761669 : Rat) / 274877906944), ((852201523339 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G029082F03AtU_exact : edge q11EdgeS001G029082F03U q11EdgeS001G029082Y = q11EdgeS001G029082F03 := by
  refine q11Edge082_exact q11EdgeS001G029082F03U q11EdgeS001G029082Y q11EdgeS001G029082F03LogArgument q11EdgeS001G029082F03AtanArgument q11EdgeS001G029082F03LogValue q11EdgeS001G029082F03AtanValue q11EdgeS001G029082F03
    q11EdgeS001G029082F03LogArgument_exact q11EdgeS001G029082F03AtanArgument_exact q11EdgeS001G029082F03LogValue_exact q11EdgeS001G029082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F03U = N3.frac (73949206957872529989) (12535586291083805000) := rfl
  have hBridge5 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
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
  have hInt17 : 0 < (12535586291083805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12535586291083804999 rfl
  have hInt18 : (0 : Int) * 12535586291083805000 ≤ (73949206957872529989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73949206957872529989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G029082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2507117258216761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2507117258216760 rfl
  have hInt22 : (0 : Int) * 2507117258216761 ≤ (305465275500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305465275500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G029082F03LogValue.lo = N3.frac (975827677395) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G029082F03LogValue.hi = N3.frac (1951655354791) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (975827677395 : Int) * (549755813888 : Int) = (975827677395 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F03LogValue.lo) = N3.frac (975827677395) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1951655354791 : Int) * (1099511627776 : Int) = (1951655354791 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F03LogValue.hi) = N3.frac (1951655354791) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G029082F03AtanValue.lo = N3.frac (426100761669) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G029082F03AtanValue.hi = N3.frac (852201523339) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((975827677395 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (426071863507 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F03LogValue.lo) - (1 : Rat)) = N3.frac (426071863507) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6891511444018032495390883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (73949206957872529989 : Int) * (426071863507 : Int) * (6891511444018032495390883840000 : Int) = (31507676413405559296577972211423 : Int) * 12535586291083805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F03LogValue.lo) - (1 : Rat))) = N3.frac (31507676413405559296577972211423) (6891511444018032495390883840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (21535973262556351548096512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (305465275500000 : Int) * (426100761669 : Int) * (21535973262556351548096512 : Int) = (4067468329811903900296875 : Int) * 2507117258216761 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G029082Y * q11EdgeS001G029082F03AtanValue.lo) = N3.frac (4067468329811903900296875) (21535973262556351548096512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6891511444018032495390883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (21535973262556351548096512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6891511444018032495390883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31507676413405559296577972211423 : Int) * 21535973262556351548096512 + (4067468329811903900296875 : Int) * 6891511444018032495390883840000) * (6891511444018032495390883840000 : Int) = (32809266278945368544672972211423 : Int) * 6891511444018032495390883840000 * 21535973262556351548096512 := rfl
  have hBridge57 : ((q11EdgeS001G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F03AtanValue.lo)) = N3.frac (32809266278945368544672972211423) (6891511444018032495390883840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1951655354791 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (852143727015 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F03LogValue.hi) - (1 : Rat)) = N3.frac (852143727015) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2756604577607212998156353536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (73949206957872529989 : Int) * (852143727015 : Int) * (2756604577607212998156353536000 : Int) = (12603070565377013560022763390567 : Int) * 12535586291083805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F03LogValue.hi) - (1 : Rat))) = N3.frac (12603070565377013560022763390567) (2756604577607212998156353536000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (43071946525112703096193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (305465275500000 : Int) * (852201523339 : Int) * (43071946525112703096193024 : Int) = (8134936659633353590453125 : Int) * 2507117258216761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G029082Y * q11EdgeS001G029082F03AtanValue.hi) = N3.frac (8134936659633353590453125) (43071946525112703096193024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2756604577607212998156353536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (43071946525112703096193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2756604577607212998156353536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12603070565377013560022763390567 : Int) * 43071946525112703096193024 + (8134936659633353590453125 : Int) * 2756604577607212998156353536000) * (2756604577607212998156353536000 : Int) = (13123706511593548189811763390567 : Int) * 2756604577607212998156353536000 * 43071946525112703096193024 := rfl
  have hBridge77 : ((q11EdgeS001G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F03AtanValue.hi)) = N3.frac (13123706511593548189811763390567) (2756604577607212998156353536000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6891511444018032495390883840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5234580260882 : Int) * 6891511444018032495390883840000 ≤ (32809266278945368544672972211423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 247567094041656021959204405248 rfl
  have hInt80 : (32809266278945368544672972211423 : Int) * 1099511627776 < ((5234580260882 : Int)+1) * 6891511444018032495390883840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6643944349976376473431679434751 rfl
  have hBridge81 : (rdn ((q11EdgeS001G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F03AtanValue.lo))) = N3.frac (5234580260882) 1099511627776 := root129_rdn_cert (5234580260882 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2756604577607212998156353536000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5234580260889 : Int)-1) * 2756604577607212998156353536000 < (13123706511593548189811763390567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492727199560429105645713620991 rfl
  have hInt84 : (13123706511593548189811763390567 : Int) * 1099511627776 ≤ (5234580260889 : Int) * 2756604577607212998156353536000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2263877378046783892510639915008 rfl
  have hBridge85 : (rup ((q11EdgeS001G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F03AtanValue.hi))) = N3.frac (5234580260889) 1099511627776 := root129_rup_cert (5234580260889 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G029082F03.g.lo = N3.frac (2617290130441) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5234580260882 : Int) * 549755813888 = (2617290130441 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F03AtanValue.lo))) = q11EdgeS001G029082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G029082F03.g.hi = N3.frac (5234580260889) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5234580260889 : Int) * 1099511627776 = (5234580260889 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F03AtanValue.hi))) = q11EdgeS001G029082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G029082F03.l.lo = N3.frac (975827677395) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (975827677395 : Int) * 549755813888 = (975827677395 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F03LogValue.lo) = q11EdgeS001G029082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G029082F03.l.hi = N3.frac (1951655354791) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1951655354791 : Int) * 1099511627776 = (1951655354791 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F03LogValue.hi) = q11EdgeS001G029082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G029082F03.a.lo = N3.frac (426100761669) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (426100761669 : Int) * 274877906944 = (426100761669 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G029082F03AtanValue.lo = q11EdgeS001G029082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G029082F03.a.hi = N3.frac (852201523339) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (852201523339 : Int) * 549755813888 = (852201523339 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G029082F03AtanValue.hi = q11EdgeS001G029082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G029082F03_exact : edge (q11EdgeS001G029082X + frequencyEdge 3) q11EdgeS001G029082Y = q11EdgeS001G029082F03 := by
  rw [q11EdgeS001G029082F03U_exact]
  exact q11EdgeS001G029082F03AtU_exact

end Li2Lean.P0.Q11Data
end
